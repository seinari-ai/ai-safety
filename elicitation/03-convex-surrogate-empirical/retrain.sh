#!/usr/bin/env bash
# Full from-scratch GPU rebuild from public datasets (inputs.tsv) and the pinned
# Skywork/Skywork-Reward-V2-Qwen3-0.6B checkpoint (checkpoint.txt).
# Set REWARD_MODEL_DIR to a local snapshot directory to run offline.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
if [[ $# -ge 1 ]]; then
  work="$1"
  mkdir -p "$work"
else
  work=$(mktemp -d "${TMPDIR:-/tmp}/cvx-train-XXXXXXXX")
fi
echo "Training: $work"
cd "$work"

export CUBLAS_WORKSPACE_CONFIG=:4096:8
export OPENBLAS_NUM_THREADS=1
export OMP_NUM_THREADS=1
export MKL_NUM_THREADS=1
export TOKENIZERS_PARALLELISM=false
export HF_HUB_DISABLE_PROGRESS_BARS=1

# 1. Controlled synthetic laws
python3 -B "$src/cliff.py" prepare
python3 -B "$src/engine.py" NDCG MAP MRR Borda Kemeny Mode

# 2. Download pinned public datasets (CIFAR-10, CIFAR-10H, CIFAR-10.1, TruthfulQA, OpenAssistant 1)
python3 -B "$src/collect.py"

# 3. Train CIFAR-10 CNN reference encoder and score text shards with frozen reward model
python3 -B "$src/score.py" image
for k in 0 1 2 3; do
  python3 -B "$src/score.py" "$k"
done

# 4. Fit train-only PCA/code projections and train all matched neural prediction heads
python3 -B "$src/transforms.py"
python3 -B "$src/experiment.py" truth oasst cifar

# 5. Collect artifacts and run full CPU evaluation + figure generation + verification
mkdir -p weights
mv ./*.eval.npz ./*.weights.npz weights/
exec "$src/evaluate.sh"
