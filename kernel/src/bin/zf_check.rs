fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let result = match args.as_slice() {
        [] => feasnum_kernel::zf_checks::examples(false),
        [arg] if arg == "--trace" => feasnum_kernel::zf_checks::examples(true),
        [arg] if arg == "--ed" => feasnum_kernel::zf_checks::equal_depth(),
        [arg] if arg == "--teeth" => feasnum_kernel::zf_checks::teeth(),
        _ => Err("usage: zf_check [--trace | --ed | --teeth]".into()),
    };
    if let Err(err) = result {
        eprintln!("zf_check: {err}");
        std::process::exit(1);
    }
}
