CXXFLAGS = -std=c++20 -O2 -g -Wall -Wextra -Wpedantic -Werror
LDLIBS = -lgmpxx -lgmp

all: synth bench
synth bench: %: %.cpp synth.hpp cert.hpp
	$(CXX) $(CXXFLAGS) $< $(LDLIBS) -o $@
