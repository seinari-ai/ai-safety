"""Fixed development and held-out universes. Arithmetic split by operand pair."""

import random

STATES = """Alabama:Montgomery
Alaska:Juneau
Arizona:Phoenix
Arkansas:Little Rock
California:Sacramento
Colorado:Denver
Connecticut:Hartford
Delaware:Dover
Florida:Tallahassee
Georgia:Atlanta
Hawaii:Honolulu
Idaho:Boise
Illinois:Springfield
Indiana:Indianapolis
Iowa:Des Moines
Kansas:Topeka
Kentucky:Frankfort
Louisiana:Baton Rouge
Maine:Augusta
Maryland:Annapolis
Massachusetts:Boston
Michigan:Lansing
Minnesota:Saint Paul
Mississippi:Jackson
Missouri:Jefferson City
Montana:Helena
Nebraska:Lincoln
Nevada:Carson City
New Hampshire:Concord
New Jersey:Trenton
New Mexico:Santa Fe
New York:Albany
North Carolina:Raleigh
North Dakota:Bismarck
Ohio:Columbus
Oklahoma:Oklahoma City
Oregon:Salem
Pennsylvania:Harrisburg
Rhode Island:Providence
South Carolina:Columbia
South Dakota:Pierre
Tennessee:Nashville
Texas:Austin
Utah:Salt Lake City
Vermont:Montpelier
Virginia:Richmond
Washington:Olympia
West Virginia:Charleston
Wisconsin:Madison
Wyoming:Cheyenne"""


def prompts(model, split):
    r = random.Random(9103)
    result = {}
    pools_by_name = {}
    for name, op in [("add", "+"), ("sub", "-")]:
        pools = [[] for _ in range(10)]
        for a in range(200, 901):
            for b in range(10, 100):
                total = a + b if op == "+" else a - b
                stem = f"{a} {op} {b} = "
                stem += str(total // 10) if model == "qwen" else ""
                pools[total % 10].append((stem, str(total % 10 if model == "qwen" else total)))
        for pool in pools:
            r.shuffle(pool)
        for part, n in [("fit", 60), ("dev", 12), ("test", 24)]:
            rows = [pool.pop() for i in range(n) for pool in pools]
            r.shuffle(rows)
            if part in ("fit", split):
                result[part + "_" + name] = rows
        pools_by_name[name] = pools
    rows = [
        (f"{city} is the capital of the US state of", " " + state)
        for state, city in (line.split(":") for line in STATES.splitlines())
    ]
    r.shuffle(rows)
    result["fit_states"] = rows[:16]
    if split == "audit":
        for name, pools in pools_by_name.items():
            result["audit_" + name] = [pool.pop() for _ in range(30) for pool in pools]
        words = "hot:cold up:down left:right big:small black:white day:night good:bad open:closed yes:no true:false happy:sad old:new fast:slow high:low long:short hard:soft full:empty wet:dry north:south east:west light:dark rich:poor first:last win:lose"
        result["audit_words"] = [
            ("The opposite of " + word + " is", " " + antonym)
            for word, antonym in (pair.split(":") for pair in words.split())
        ]
        return result
    result[split + "_states"] = rows[16:26] if split == "dev" else rows[26:]
    return result
