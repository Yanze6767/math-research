#include "small.hpp"
int main() {
    long long verified = 0;
    for (int n = 1; n < small::limit; n++) {
        verified += small::audit(n);
        if (n % 10 == 9) {
            cout << "Words checked through order " << n << " " << verified << endl;
        }
    }
}
