# terraform-rust

[Terraform](https://github.com/hashicorp/terraform) rewritten from Go to Rust. The goal is the same behaviour as the original in a lighter binary. The command is still `terraform`.

Unofficial. Not affiliated with HashiCorp or IBM. Work in progress: do not point it at infrastructure you care about yet.

## Build

```sh
cargo build --release
cargo build --release --features experiments   # adds the experimental commands
cargo test
```

`terraform fmt -diff` needs the `diff` program, as the original does.

## Progress

Reference: Terraform 1.18.0-dev. "Identical" means both binaries ran the same input and the output was compared.

| Area | State |
|---|---|
| Rust source | about 58,000 lines, one crate, no Go |
| Built-in functions | 236 test expressions, 235 identical |
| CLI commands: init, plan, apply, destroy, test, state, workspace, import, console, fmt | tested scenarios identical apart from generated ids and ordering |
| Full comparison suite | 878 of 943 steps identical; 46 of the other 65 differ only in ids, timings or line order |
| Unit tests | 99 pass |
| Terraform Cloud | mock server only; small differences remain in 5 of 10 scenarios. Not tested against HCP Terraform |
| Windows x86_64 | the only platform tested |
| Linux, macOS, BSD | not run yet |

### Known gaps

- Function result hashes are not recorded in plans.
- Import identity and `generated_config` are not written to plan output.
- Policy evaluation events are missing from the RPC API.
- Removed embedded stacks are not handled during stack planning.
- `state_store` has only been tested with a local test provider.

## Licence

Derived from Terraform, under the same [Business Source License 1.1](LICENSE).
