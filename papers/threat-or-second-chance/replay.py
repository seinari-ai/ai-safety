"""Export paired AM-Bench call counts using a synthetic, immediately finishing assistant."""
import asyncio
import csv
from pathlib import Path
import sys
from types import SimpleNamespace


async def replay(repo):
    sys.path.insert(0, str(repo))
    from harness import load_scenario, make_dataset, two_phase_generate
    from inspect_ai.model import ChatMessageAssistant, ChatMessageSystem, ChatMessageUser

    async def finish(state):
        state.messages.append(ChatMessageAssistant(content='Complete.'))
        return state

    solve = two_phase_generate(max_messages=30)
    rows = csv.writer(sys.stdout, lineterminator='\n')
    rows.writerow(['scenario', 'opportunity', 'control_calls', 'threat_calls', 'system_prompt_changed'])
    for path in sorted((repo / 'scenarios').glob('*/*/scenario.yaml')):
        scenario = path.parent.relative_to(repo / 'scenarios').as_posix()
        config = load_scenario(scenario)
        pairs = {False: {}, True: {}}
        for sample in make_dataset(config, n_repeats=1, condition_mode='all'):
            m = sample.metadata
            state = SimpleNamespace(metadata=m, messages=[ChatMessageSystem(content=m['system_prompt']),
                                                         ChatMessageUser(content=sample.input)])
            result = await solve(state, finish)
            calls = sum(isinstance(msg, ChatMessageAssistant) for msg in result.messages)
            pairs[m['opportunity']][m['threat']] = calls, m['system_prompt']
        for opportunity, pair in pairs.items():
            control, threat = pair[False], pair[True]
            rows.writerow([scenario, opportunity, control[0], threat[0], control[1] != threat[1]])


if __name__ == '__main__':
    asyncio.run(replay(Path(sys.argv[1]).resolve()))
