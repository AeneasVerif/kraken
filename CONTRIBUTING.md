# Contributing

See [GUIDELINES.md](GUIDELINES.md) for coding, semantics design, proof, testing,
and PR standards.

## Submitting a pull request

Submitting pull requests is only allowed for collaborators. If you would like to
contribute, please reach out to us on the [Kraken
channel](https://leanprover.zulipchat.com/#narrow/channel/666579-Kraken) over at the Lean
Zulip, mentioning:
- what feature you would like to contribute
- a link to the issue(s) that your pull request fixes
- why your contribution will bring more value than just prompting an agent to
  fix the request -- what have you to bring that we can't do already with a
  simple prompt?
- your github username to be added.

## Pull request reviews

- You can request a reviewer on your PR or ping someone in a PR comment to ask for a review
  (keep work-in-progress PRs as drafts until ready).
- Maintainers check PRs without a reviewer at least once a week and assign one.
- A PR usually has one reviewer, unless there is a decision that several people should take a look.
  When asking multiple reviewers, note what each person should look at and wait for all of them before merging.
  Once a PR has a reviewer, that person is expected to review it,
  so please check with them before reviewing a PR that already has one to avoid duplicating work.
- If you are asked to review a PR and cannot get to it within a few days (or are not the right reviewer),
  let the author know or suggest someone else so the PR does not sit blocked.
- If you do not get a response within a week,
  feel free to ping the reviewer or ask someone else to take a look.

## Reviewing semantics

All changes to semantics should follow the
[semantics design guidelines](GUIDELINES.md#semantics) and be thoroughly checked
against the
[Intel SDM](https://www.intel.com/content/www/us/en/developer/articles/technical/intel-sdm.html)
([online preview](https://intel.github.io/SDM/sdm.html))
or the [Arm ARM](https://developer.arm.com/documentation/ddi0487/latest/)
([A64 ISA](https://developer.arm.com/documentation/ddi0602/latest/))
by two maintainers.
As a maintainer proposing a change,
please review your own edits
and flag TODOs for anything not corroborated by an authoritative reference.

Here are some common but easy-to-forget considerations to look out for:

- Some operations have multiple outputs.
  All effects observable through modeled state need to be captured correctly.
- Outputs may be implicit (not apparent from the syntax),
  for example to flag registers or for the high half of a wide output.
- Multiple destinations of the same kind (e.g. registers or memory),
  if one or more of these is selectable,
  we need a decision about which write wins if the same destination is selected
- For operations that write to registers and memory,
  do the writes to registers affect the calculation of the destination address?
- When accessing memory, what width is used for address computations?
- For control instructions, what width is used for code-address computations?
- When computing an operation on different-width inputs,
  is the shorter one sign-extended or zero-extended?
- When computing immediates during assembly,
  is there overflow, at what width, and is it signed or unsigned?
- Can the instruction trap, or raise an exception, or fault?

Please also flag any aspects of a change or issue that you are not confident about.

## Automatically generated content

Use of automated tooling to generate code or text must be disclosed fully and specifically:
describe the workflow used and which parts of the change it produced (briefly if possible).
Generated prose must be explicitly marked, so no reader has to guess whether text is human or machine.

- We expect any new issue, pull request, or comment, to start with a human
  summary (i.e., the text you can stand behind), followed by AI-generated text wrapped in
  a `<details>` block:

      <details>
      <summary>generated explanation</summary>
      This test used to fail because foo ate the bar.
      </details>

- Generated **source-code comments** can be added by exception only.
  Prefer a human summary of the context and references needed to regenerate the longer comment.
  Any exception must be specifically requested during code review.

Authors must review, understand, and be ready to defend every change themselves before opening a PR.
A human reply must get a human reply; automated review/issue conversation is not allowed.

Be especially wary of machine-generated abstractions and definition factoring.
Prefer to check in a more pedestrian, concrete approach first,
and introduce the abstraction only once the right interface is clear to humans.

For informative context, see [Chromium AI Coding
Policy](https://chromium.googlesource.com/chromium/src/+/main/agents/ai_policy.md),
[Contributing to
mathlib](https://leanprover-community.github.io/contribute/index.html),
[Kaashoek & Zeldovich xv6-AI § 9](https://arxiv.org/abs/2609.04043)
