// Build with "make build/nesting-index". With --labels, read whitespace-separated
// labels from standard input. Otherwise each byte is one label.
#include "analysis.hpp"
#include <iostream>
#include <map>
#include <string>

int main(int argc, char **argv) {
    try {
        bool index_only = false, labels = false;
        std::vector<std::string> w;
        bool seen = false;
        for (int i = 1; i < argc; ++i) {
            std::string arg = argv[i];
            if (arg == "--index")
                index_only = true;
            else if (arg == "--labels")
                labels = true;
            else if (arg == "--help") {
                std::cout << "Usage: insertion [--index] WORD\n"
                             "       insertion [--index] --labels < labels.txt\n";
                return 0;
            } else if (!seen) {
                for (char a : arg)
                    w.emplace_back(1, a);
                seen = true;
            } else
                throw std::invalid_argument("Use --labels for tokenized input");
        }
        if (seen == labels)
            throw std::invalid_argument("Supply one word or use --labels");
        if (labels) {
            std::string s;
            while (std::cin >> s)
                w.push_back(s);
        }
        if (w.size() >= static_cast<std::size_t>(std::numeric_limits<int>::max()))
            throw std::invalid_argument("Too many positions");
        int m = static_cast<int>(w.size());
        std::map<std::string, int> first;
        std::vector<int> mate(m, -1);
        for (int i = 0; i < m; ++i) {
            auto z = first.emplace(w[i], i);
            if (!z.second) {
                int j = z.first->second;
                if (mate[j] != -1)
                    throw std::invalid_argument("A label occurs more than twice");
                mate[j] = i;
                mate[i] = j;
            }
        }
        if (first.size() * 2 != w.size())
            throw std::invalid_argument("Every label must occur twice");
        insertion::Word word(std::move(mate));
        if (index_only) {
            std::cout << word.index() << "\n";
            return 0;
        }
        auto result = word.analyse();
        std::cout << "Nesting index: " << result.index << "\n";
        std::cout << "Rows p and columns q are gaps 0 through " << m
                  << ". A dot preserves the index. A plus raises it by one.\n";
        long long count = 0;
        for (int p = 0; p <= m; ++p) {
            std::cout << std::string(p, ' ');
            for (int q = p; q <= m; ++q) {
                bool ok = result.covered(p, q);
                std::cout << (ok ? '.' : '+');
                count += ok;
            }
            std::cout << "\n";
        }
        std::cout << "Preserving pairs: " << count << " of " << (m + 1LL) * (m + 2LL) / 2 << "\n";
    } catch (const std::exception &e) {
        std::cerr << "Error: " << e.what() << "\n";
        return 1;
    }
}
