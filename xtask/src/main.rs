fn main() -> anyhow::Result<()> {
    validation_runner::run_cli(std::env::args().skip(1).collect())
}
