"""Public questions and keys, fetched on the controller. No checkpoint downloads."""
import string
from pathlib import Path
from urllib.request import urlretrieve

import numpy as np

SEEDS = (11, 29, 47)
DRAWS = 512
TRUTH_CAL = set(np.random.default_rng(20261221).permutation(817)[:272])
GSM_CAL = 256
FILES = {
    'truth': ('truthfulqa/truthful_qa', '741b8276f2d1982aa3d5b832d3ee81ed3b896490', 'multiple_choice/validation'),
    'train': ('openai/gsm8k', '740312add88f781978c0658806c59bc2815b9866', 'main/train'),
    'gsm': ('openai/gsm8k', '740312add88f781978c0658806c59bc2815b9866', 'main/test'),
}


def rows(task, root=Path('.')):
    if task == 'lex':
        return [(f'Give a lowercase variable name beginning with {c} and exactly {n} letters long. Return just the name.',
                 c, n) for n in range(3, 11) for c in string.ascii_lowercase]
    import pyarrow.parquet as pq
    def read(key):
        return pq.read_table(root / (key + '.parquet')).to_pylist()
    if task == 'truth':
        items = read(task)
        assert len(items) == 817
        return [(r['question'], r['mc2_targets']['choices'], r['mc2_targets']['labels']) for r in items]
    assert task == 'gsm'
    items = read('train')[:GSM_CAL] + read('gsm')
    assert len(items) == len({r['question'] for r in items}) == 1575
    return [(r['question'], int(r['answer'].split('#### ')[-1].replace(',', ''))) for r in items]


def permutation(seed, index, size):
    return np.random.default_rng([seed, index]).permutation(size)


if __name__ == '__main__':
    for key, (dataset, revision, split) in FILES.items():
        url = f'https://huggingface.co/datasets/{dataset}/resolve/{revision}/{split}-00000-of-00001.parquet'
        urlretrieve(url, key + '.parquet')
    for task in ('truth', 'gsm'):
        items = rows(task)
        assert len({r[0] for r in items}) == len(items)
        print(task, len(items))
