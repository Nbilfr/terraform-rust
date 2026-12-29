//! Terminal size, colors and interrupts through the platform's own API.

use std::sync::atomic::{AtomicUsize, Ordering};

/// How many times the user has asked to stop.
pub static INTERRUPTS: AtomicUsize = AtomicUsize::new(0);

fn interrupted() {
    crate::core::STOP.store(true, Ordering::Relaxed);
    if INTERRUPTS.fetch_add(1, Ordering::Relaxed) >= 1 {
        std::process::exit(1);
    }
}

#[cfg(windows)]
mod sys {
    type Handle = *mut core::ffi::c_void;

    #[repr(C)]
    #[derive(Default)]
    struct ScreenInfo {
        size: [i16; 2],
        cursor: [i16; 2],
        attributes: u16,
        window: [i16; 4],
        max: [i16; 2],
    }

    /// How far local time is ahead of UTC, in seconds.
    pub fn utc_offset() -> i64 {
        // TIME_ZONE_INFORMATION: the bias first, the daylight bias last.
        let mut t = [0i32; 43];
        // SAFETY: the buffer has the size and alignment of the structure.
        let which = unsafe { GetTimeZoneInformation(t.as_mut_ptr()) };
        let extra = match which {
            2 => t[42],
            1 => t[21],
            _ => 0,
        };
        -i64::from(t[0] + extra) * 60
    }

    extern "system" {
        fn GetTimeZoneInformation(info: *mut i32) -> u32;
        fn GetStdHandle(which: u32) -> Handle;
        fn GetConsoleMode(h: Handle, mode: *mut u32) -> i32;
        fn SetConsoleMode(h: Handle, mode: u32) -> i32;
        fn GetConsoleScreenBufferInfo(h: Handle, info: *mut ScreenInfo) -> i32;
        fn SetConsoleCtrlHandler(f: Option<unsafe extern "system" fn(u32) -> i32>, add: i32) -> i32;
    }

    /// Turns echo of typed text on or off; false if this is no console.
    pub fn echo(on: bool) -> bool {
        // SAFETY: as in `init`.
        unsafe {
            let h = GetStdHandle(-10i32 as u32);
            let mut mode = 0;
            GetConsoleMode(h, &mut mode) != 0 && SetConsoleMode(h, if on { mode | 4 } else { mode & !4 }) != 0
        }
    }

    const STDOUT: u32 = -11i32 as u32;
    const STDERR: u32 = -12i32 as u32;

    unsafe extern "system" fn on_ctrl(kind: u32) -> i32 {
        // Ctrl+C and Ctrl+Break; anything else keeps its default behavior.
        if kind > 1 {
            return 0;
        }
        super::interrupted();
        1
    }

    pub fn init() {
        // SAFETY: plain console calls with valid out-pointers; handles that
        // are not consoles make GetConsoleMode fail and are left alone.
        unsafe {
            for h in [STDOUT, STDERR] {
                let h = GetStdHandle(h);
                let mut mode = 0;
                if GetConsoleMode(h, &mut mode) != 0 {
                    SetConsoleMode(h, mode | 4);
                }
            }
            SetConsoleCtrlHandler(Some(on_ctrl), 1);
        }
    }

    pub fn columns() -> Option<usize> {
        let mut i = ScreenInfo::default();
        // SAFETY: `i` matches CONSOLE_SCREEN_BUFFER_INFO and outlives the call.
        let ok = unsafe { GetConsoleScreenBufferInfo(GetStdHandle(STDOUT), &mut i) };
        (ok != 0).then(|| (i.window[2] - i.window[0] + 1).max(20) as usize)
    }
}

#[cfg(unix)]
mod sys {
    /// How far local time is ahead of UTC, in seconds.
    pub fn utc_offset() -> i64 {
        #[repr(C)]
        struct Tm {
            fields: [i32; 9],
            gmtoff: std::ffi::c_long,
            zone: *const u8,
        }
        extern "C" {
            fn time(t: *mut std::ffi::c_long) -> std::ffi::c_long;
            fn localtime_r(t: *const std::ffi::c_long, out: *mut Tm) -> *mut Tm;
        }
        let mut tm = Tm { fields: [0; 9], gmtoff: 0, zone: std::ptr::null() };
        // SAFETY: both pointers are to values that live through the calls.
        unsafe {
            let now = time(std::ptr::null_mut());
            if localtime_r(&now, &mut tm).is_null() {
                return 0;
            }
        }
        tm.gmtoff as i64
    }

    use core::ffi::{c_int, c_ulong};

    extern "C" {
        fn signal(sig: c_int, f: extern "C" fn(c_int)) -> usize;
        fn ioctl(fd: c_int, req: c_ulong, ...) -> c_int;
    }

    /// Turns echo of typed text on or off; false if this is no terminal.
    pub fn echo(on: bool) -> bool {
        std::process::Command::new("stty").arg(if on { "echo" } else { "-echo" }).stderr(std::process::Stdio::null()).status().is_ok_and(|s| s.success())
    }

    extern "C" fn on_signal(_: c_int) {
        super::interrupted();
    }

    pub fn init() {
        // SAFETY: the handler only touches atomics or ends the process.
        unsafe {
            signal(2, on_signal);
            signal(15, on_signal);
        }
    }

    pub fn columns() -> Option<usize> {
        let req: c_ulong = if cfg!(any(target_os = "macos", target_os = "freebsd")) { 0x40087468 } else { 0x5413 };
        let mut size = [0u16; 4];
        // SAFETY: `size` matches struct winsize and outlives the call.
        let ok = unsafe { ioctl(1, req, size.as_mut_ptr()) };
        (ok == 0 && size[1] > 0).then_some(size[1] as usize)
    }
}

pub use sys::{columns, init};

/// Reads a line without showing it on the screen.
pub fn secret() -> Option<String> {
    let hidden = sys::echo(false);
    let l = crate::session::read_line();
    if hidden {
        sys::echo(true);
    }
    l
}

/// How far local time is ahead of UTC, in seconds.
pub fn utc_offset() -> i64 {
    sys::utc_offset()
}
