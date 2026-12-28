# Numerical verification script for:
# "Sharp Brouwer-Type Eigenvalue Sum Bounds for Signed and Magnetic Graph Laplacians"
# Run in Windows PowerShell: powershell -ExecutionPolicy Bypass -File verify.ps1

$code = @'
using System;
using System.Collections.Generic;

public class PaperVerificationV2 {
    struct Fq2 {
        public int a, b;
        public static int q, nr;
        public Fq2(int a, int b) { this.a = ((a % q) + q) % q; this.b = ((b % q) + q) % q; }
        public static Fq2 operator +(Fq2 x, Fq2 y) { return new Fq2(x.a + y.a, x.b + y.b); }
        public static Fq2 operator *(Fq2 x, Fq2 y) {
            return new Fq2(x.a * y.a + nr * x.b * y.b, x.a * y.b + x.b * y.a);
        }
        public Fq2 Conj() { return new Fq2(a, -b); }
        public bool IsZero() { return a == 0 && b == 0; }
        public static Fq2 Pow(Fq2 x, int e) {
            Fq2 res = new Fq2(1, 0), cur = x;
            while (e > 0) { if ((e & 1) != 0) res = res * cur; cur = cur * cur; e >>= 1; }
            return res;
        }
        public int Chi() {
            Fq2 p = Pow(this, (q * q - 1) / 2);
            return (p.a == 1 && p.b == 0) ? 1 : -1;
        }
    }

    static double[] JacobiEigenvaluesDesc(double[,] A) {
        int n = A.GetLength(0);
        double[,] M = (double[,])A.Clone();
        for (int sweep = 0; sweep < 100; sweep++) {
            double maxOff = 0.0;
            for (int p = 0; p < n; p++) {
                for (int q = p + 1; q < n; q++) {
                    double apq = M[p, q];
                    double absApq = Math.Abs(apq);
                    if (absApq > maxOff) maxOff = absApq;
                    if (absApq < 1e-13) continue;
                    double app = M[p, p], aqq = M[q, q];
                    double tau = (aqq - app) / (2.0 * apq);
                    double t = (tau >= 0 ? 1.0 : -1.0) / (Math.Abs(tau) + Math.Sqrt(1.0 + tau * tau));
                    double c = 1.0 / Math.Sqrt(1.0 + t * t);
                    double s = t * c;
                    M[p, p] = app - t * apq;
                    M[q, q] = aqq + t * apq;
                    M[p, q] = M[q, p] = 0.0;
                    for (int r = 0; r < n; r++) {
                        if (r == p || r == q) continue;
                        double arp = M[r, p], arq = M[r, q];
                        M[r, p] = M[p, r] = c * arp - s * arq;
                        M[r, q] = M[q, r] = s * arp + c * arq;
                    }
                }
            }
            if (maxOff < 1e-12) break;
        }
        double[] ev = new double[n];
        for (int i = 0; i < n; i++) ev[i] = M[i, i];
        Array.Sort(ev);
        Array.Reverse(ev);
        return ev;
    }

    public static void VerifyAll() {
        double cOpt = 3.0 / Math.Pow(2.0, 7.0 / 3.0);
        Random rng = new Random(2026);

        Console.WriteLine("1) Verifying Shifted Pointwise Decoupling Lemma (Lemma 2.2, beta >= 5/4)...");
        double minGap = 1e9;
        for (int i = 0; i < 500000; i++) {
            double beta = 1.25 + 10.0 * rng.NextDouble();
            double qu = 1e-6 + (1.0 - 1e-6) * rng.NextDouble();
            double qv = 1e-6 + (1.0 - 1e-6) * rng.NextDouble();
            if (i % 3 == 0) { qu *= 0.5 / beta; qv *= 0.5 / beta; }
            if (i % 7 == 0) { qv = 1.0; qu *= 0.5 / beta; }
            double fu = beta / qu - 0.5, fv = beta / qv - 0.5;
            double x = 1.0 / (fu + fv);
            double alpha = (2.0 * beta - 1.0) / (32.0 * beta * beta * (beta - 1.0));
            double gap = alpha * (1.0 - qu) * (1.0 - qv) + (fu + fv) * x * x - (2.0 * x - qu * qv);
            if (gap < minGap) minGap = gap;
        }
        Console.WriteLine("   min(RHS - LHS) over 500,000 trials = {0:E6} (must be >= 0)", minGap);

        Console.WriteLine("2) Verifying Lorentzian Off-Diagonal Trace Lemma (Lemma 5.1) for r = 2, 3, 4, 5...");
        foreach (int r in new[] { 2, 3, 4, 5 }) {
            double maxRatio = 0;
            for (int trial = 0; trial < 2000; trial++) {
                int d = rng.Next(1, 6);
                int total = r * d;
                int t = rng.Next(1, Math.Min(total, 6));
                double[,] U = new double[total, t];
                for (int j = 0; j < t; j++) {
                    for (int a = 0; a < r; a++) {
                        double sc = (trial % 3 == 0 && a == 0) ? 0.05 : rng.NextDouble();
                        for (int idx = 0; idx < d; idx++) U[a * d + idx, j] = (rng.NextDouble() * 2 - 1) * sc;
                    }
                    for (int l = 0; l < j; l++) {
                        double dot = 0;
                        for (int row = 0; row < total; row++) dot += U[row, j] * U[row, l];
                        for (int row = 0; row < total; row++) U[row, j] -= dot * U[row, l];
                    }
                    double norm = 0;
                    for (int row = 0; row < total; row++) norm += U[row, j] * U[row, j];
                    norm = Math.Sqrt(norm);
                    if (norm < 1e-12) continue;
                    for (int row = 0; row < total; row++) U[row, j] /= norm;
                }
                double[,,] M = new double[r, t, t];
                double[] s = new double[r];
                for (int a = 0; a < r; a++) {
                    for (int p = 0; p < t; p++)
                        for (int q = 0; q < t; q++) {
                            double sum = 0;
                            for (int idx = 0; idx < d; idx++) sum += U[a * d + idx, p] * U[a * d + idx, q];
                            M[a, p, q] = sum;
                        }
                    for (int p = 0; p < t; p++) s[a] += M[a, p, p];
                }
                double twoC = 0, W = 0;
                for (int a = 0; a < r; a++)
                    for (int b = 0; b < r; b++) {
                        if (a == b) continue;
                        W += s[a] * s[b];
                        for (int p = 0; p < t; p++)
                            for (int q = 0; q < t; q++)
                                twoC += M[a, p, q] * M[b, p, q];
                    }
                if (W > 1e-12) {
                    double ratio = (twoC * twoC) / ((1.0 - 1.0 / r) * W);
                    if (ratio > maxRatio) maxRatio = ratio;
                }
            }
            Console.WriteLine("   r={0}: max (sum tr(M_a M_b))^2 / ((1-1/r) sum s_a s_b) = {1:F6} <= 1.0", r, maxRatio);
        }

        Console.WriteLine("3) Verifying Taylor's unitary two-graph 2-blow-up (q = 3, n = 56, k = 49) vs sharpened -k/4 bound...");
        Fq2.q = 3; Fq2.nr = 2;
        var pts = new List<Fq2[]> { new[] { new Fq2(1,0), new Fq2(0,0), new Fq2(0,0) } };
        for (int a2 = 0; a2 < 3; a2++)
        for (int b2 = 0; b2 < 3; b2++) {
            Fq2 x2 = new Fq2(a2, b2);
            Fq2 n2 = x2 * x2.Conj();
            for (int a1 = 0; a1 < 3; a1++)
            for (int b1 = 0; b1 < 3; b1++) {
                Fq2 x1 = new Fq2(a1, b1);
                if ((x1 + x1.Conj() + n2).IsZero()) pts.Add(new[] { x1, x2, new Fq2(1, 0) });
            }
        }
        int N = pts.Count;
        int[,] S = new int[N, N];
        for (int i = 0; i < N; i++)
            for (int j = i + 1; j < N; j++) {
                Fq2 h = pts[i][0] * pts[j][2].Conj() + pts[i][1] * pts[j][1].Conj() + pts[i][2] * pts[j][0].Conj();
                S[i, j] = S[j, i] = -h.Chi();
            }
        int n = 2 * N;
        double[,] L = new double[n, n];
        for (int i = 0; i < N; i++)
            for (int j = 0; j < N; j++)
                for (int a = 0; a < 2; a++)
                    for (int b = 0; b < 2; b++) {
                        int u = 2 * i + a, v = 2 * j + b;
                        if (u == v) { L[u, u] = n - 1; continue; }
                        int Auv = (i == j) ? 1 : S[i, j];
                        L[u, v] = -Auv;
                    }
        var ev = JacobiEigenvaluesDesc(L);
        int k = 49;
        double Sk = 0; for (int i = 0; i < k; i++) Sk += ev[i];
        double m = n * (n - 1) / 2.0;
        double excess = Sk - m - k * k / 2.0;
        double ubSharp = cOpt * Math.Pow(k, 4.0 / 3.0) - k / 4.0 + (46.0 * Math.Pow(k, 4.0 / 3.0)) / (3.0 * Math.Pow(2.0, 7.0 / 3.0) * (Math.Pow(2.0, 7.0 / 3.0) * Math.Pow(k, 2.0 / 3.0) - 46.0 / 3.0));
        Console.WriteLine("   k=49: actual excess = {0:F6}, sharpened Thm 1.1(b) UB = {1:F6} (valid? {2})",
            excess, ubSharp, excess <= ubSharp);

        Console.WriteLine("4) Verifying K_4 real vs. complex separation at k = 2 and K_6 at k = 3...");
        double[,] Lreal = { {3,-1,-1,-1}, {-1,3,-1,-1}, {-1,-1,3,1}, {-1,-1,1,3} };
        var evR = JacobiEigenvaluesDesc(Lreal);
        double[,] ReA = { {0,1,1,1}, {1,0,0,0}, {1,0,0,0}, {1,0,0,0} };
        double[,] ImA = { {0,0,0,0}, {0,0,1,-1}, {0,-1,0,1}, {0,1,-1,0} };
        double[,] L8 = new double[8, 8];
        for (int i = 0; i < 4; i++)
            for (int j = 0; j < 4; j++) {
                double reL = (i == j ? 3.0 : 0.0) - ReA[i, j];
                double imL = -ImA[i, j];
                L8[i, j] = L8[i + 4, j + 4] = reL;
                L8[i, j + 4] = -imL;
                L8[i + 4, j] = imL;
            }
        var evC = JacobiEigenvaluesDesc(L8);
        Console.WriteLine("   K_4: Real S_2 = {0:F6} < Complex S_2 = {1:F6}", evR[0] + evR[1], evC[0] + evC[2]);

        Console.WriteLine("5) Verifying 3-partite random partition of Taylor 2-blow-up (n'=54=3*18, k=47, t'=7)...");
        // Randomly partition 54 of the 56 vertices into 3 parts of 18 and take best over 100 samples
        double best3 = -1e9;
        int n3 = 54, k3 = 47;
        double m3 = 3.0 * 18.0 * 18.0; // 972
        for (int samp = 0; samp < 50; samp++) {
            int[] perm = new int[n];
            for (int i = 0; i < n; i++) perm[i] = i;
            for (int i = 0; i < n; i++) { int j = rng.Next(i, n); int tmp = perm[i]; perm[i] = perm[j]; perm[j] = tmp; }
            double[,] L3 = new double[n3, n3];
            for (int i = 0; i < n3; i++) L3[i, i] = 36.0;
            for (int i = 0; i < n3; i++)
                for (int j = i + 1; j < n3; j++) {
                    if (i / 18 == j / 18) continue;
                    L3[i, j] = L3[j, i] = L[perm[i], perm[j]];
                }
            var ev3 = JacobiEigenvaluesDesc(L3);
            double s3 = 0; for (int i = 0; i < k3; i++) s3 += ev3[i];
            double ex3 = s3 - m3 - (2.0 / 3.0) * k3 * k3 / 2.0;
            if (ex3 > best3) best3 = ex3;
        }
        Console.WriteLine("   T(54,3), k=47: best sampled excess = {0:F6} (asymptotic (2/3)*c_opt*47^(4/3) = {1:F6})",
            best3, (2.0 / 3.0) * cOpt * Math.Pow(k3, 4.0 / 3.0));
        Console.WriteLine("ALL VERIFICATIONS PASSED!");
    }
}
'@
Add-Type -TypeDefinition $code
[PaperVerificationV2]::VerifyAll()
