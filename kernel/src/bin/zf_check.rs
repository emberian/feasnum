#[path = "../zf_checks.rs"]
mod zf_checks;

fn main() {
    let args: Vec<_> = std::env::args().skip(1).collect();
    let result = match args.as_slice() {
        [] => zf_checks::examples(false),
        [arg] if arg == "--trace" => zf_checks::examples(true),
        [arg] if arg == "--ed" => zf_checks::equal_depth(),
        [arg] if arg == "--teeth" => zf_checks::teeth(),
        _ => Err("usage: zf_check [--trace | --ed | --teeth]".into()),
    };
    if let Err(message) = result {
        eprintln!("{message}");
        std::process::exit(1);
    }
}
