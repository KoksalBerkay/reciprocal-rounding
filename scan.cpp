#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>

// Integer-only checker; argument p is significand precision, including the leading bit.
using I = std::int64_t;
using Wide = __int128_t;

I even_round(Wide a, I d) {
    I q = a / d, r = a % d;
    return q + (2*r > d || (2*r == d && (q & 1)));
}

Wide floor_sum(I n, I m, I a, I b) {
    Wide ans = 0;
    for (;;) {
        ans += Wide(n)*(n-1)/2*(a/m) + Wide(n)*(b/m);
        a %= m; b %= m;
        Wide top = Wide(a)*n+b;
        if (top < m) return ans;
        n = top/m; b = top%m;
        std::swap(a,m);
    }
}

I inverse(I a, I m) {
    I r = m, s = a, x = 0, y = 1;
    while (s) {
        I q=r/s, z=r-q*s;
        r=s; s=z;
        z=x-q*y; x=y; y=z;
    }
    assert(r==1);
    return (x%m+m)%m;
}

I tie_count(I a, I d, I lo, I hi) {
    I modulus=4*d, coeff=2*a, g=std::gcd(coeff,modulus);
    if (d%g) return 0;
    modulus/=g;
    I t = Wide(d/g)*inverse((coeff/g)%modulus,modulus)%modulus;
    I first = lo + ((t-lo)%modulus+modulus)%modulus;
    return first>hi ? 0 : (hi-first)/modulus+1;
}

Wide sum_rn(I a, I d, I lo, I hi) {
    if (hi<lo) return 0;
    return floor_sum(hi-lo+1, 2*d, 2*a, 2*a*lo+d)-tie_count(a,d,lo,hi);
}

bool mismatch(I n, I x, I y, I j) {
    if (x==y) return 2*(Wide(j)*y-2*Wide(n)*n)<-n;
    I c=x<y?2:1;
    return even_round(Wide(c)*n*x,y)!=even_round(Wide(c)*j*x,2*n);
}

I mismatches(I n,I y,I j) {
    Wide a=sum_rn(2*j,2*n,n,y-1)-sum_rn(2*n,y,n,y-1);
    Wide b=sum_rn(j,2*n,y+1,2*n-1)-sum_rn(n,y,y+1,2*n-1);
    return (a<0?-a:a)+(b<0?-b:b)+mismatch(n,y,y,j);
}

int main(int argc,char**argv) {
    int p=argc>1?std::atoi(argv[1]):13;
    if (p<2||p>24) return 2;
    I n=I(1)<<(p-1);
    std::string mode=argc>2?argv[2]:"";
    if (mode=="brute") {
        for (I y=n;y<2*n;++y) {
            I j=even_round(2*Wide(n)*n,y), total=0;
            for (I x=n;x<2*n;++x) total+=mismatch(n,x,y,j);
            assert(total==mismatches(n,y,j));
        }
    }
    I survivors=0, total=0;
    std::vector<I> safe;
    for (I y=n;y<2*n;++y) {
        I j=even_round(2*Wide(n)*n,y);
        I tests[] = {n,n+1,n+2,2*n-1,2*n-2,2*n-3,y,y-1,y+1,
                     n+n/4,n+n/2,n+3*n/4};
        bool rejected=false;
        for (I x:tests) {
            if (n<=x && x<2*n && mismatch(n,x,y,j)) {rejected=true;break;}
        }
        if (rejected && mode!="full") continue;
        ++survivors;
        I count=mismatches(n,y,j);
        total+=count;
        if (count==0) safe.push_back(y);
    }
    std::cout << "p=" << p << " exact divisor tests=" << survivors << " safe numerators:";
    for (I y:safe) std::cout << ' ' << y;
    std::cout << '\n';
    if (mode=="full") std::cout << "total mismatches: " << total << '\n';
}
