mod commands;
pub mod compare;
pub mod fuzzing;
mod historical_corpus;
mod historical_io;
mod historical_fuzz;
mod historical_minimize;
pub mod historical_replay;
mod context;
mod seeded;
pub mod process;
pub(crate) mod protocol_rejection;
pub mod report;
pub mod tools;

pub fn run_cli(arguments: Vec<String>) -> anyhow::Result<()> {
    commands::run(arguments)
}
