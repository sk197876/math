(** MK2, Corollary 4.8. The two cases after integrating the
    pointwise estimate and applying the Cauchy--Schwarz inequality. *)
From mathcomp Require Import all_boot all_order all_algebra boolp reals lra.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Lemma mk2_height_tilt_absorption (R : realType) (m n : nat) (A k H I : R) :
  (m <= n)%N -> 0 <= A -> 0 <= k -> 0 <= H -> 0 <= I ->
  I <= (2*A+n%:R*k)*Num.sqrt I*Num.sqrt H + 2 * m%:R*k^+2*H ->
  Num.sqrt I <= 2*(2*A+n%:R*k)*Num.sqrt H.
Proof.
move=> hmn hA hk hH hI hBound.
pose c := 2*A+n%:R*k.
pose z := Num.sqrt I.
pose h := Num.sqrt H.
have hz0 : 0<=z := sqrtr_ge0 I.
have hh0 : 0<=h := sqrtr_ge0 H.
have hc : 0<=c by rewrite /c addr_ge0 ?mulr_ge0 ?ler0n.
have hZ : z^+2=I := sqr_sqrtr hI.
have hHs : h^+2=H := sqr_sqrtr hH.
change (z<=2*c*h).
case: (lerP (2 * m%:R*k^+2*H) (I/2))=> hCase.
- have hStep : I/2<=c*z*h.
    change (is_true (I<=c*z*h+(2 * m%:R*k^+2*H))) in hBound.
    lra.
  case: (eqVneq z 0)=> [->|hz].
  + by rewrite !mulr_ge0 ?ler0n.
  have hzPos : 0<z by rewrite lt_neqAle eq_sym hz hz0.
  have hStep' : z*z<= (2*c*h)*z.
    rewrite -expr2 hZ (mulrAC (2*c)).
    nra.
  by move: hStep'; rewrite ler_pM2r.
- have hStep : I<=4 * m%:R*k^+2*H by lra.
  have hMN : (m%:R : R) <= n%:R by rewrite ler_nat.
  have hN0 : (0 : R)<= n%:R by exact: ler0n.
  have hFactor (k0 : nat) : (k0%:R : R)<= (k0%:R)^+2.
    case: k0=> [|j].
    - by rewrite expr2 mul0r.
    - rewrite expr2 -{1}(mul1r (j.+1%:R : R)).
      by rewrite ler_wpM2r ?ler0n // ler1n.
  have hNC : n%:R*k<=c by rewrite /c lerDr mulr_ge0 ?ler0n.
  have hQ : 4 * m%:R*k^+2*H <= (2*c*h)^+2.
    rewrite !exprMn hHs.
    have ht := le_trans hMN (hFactor n).
    have hX : m%:R*k^+2<=(n%:R*k)^+2 by rewrite exprMn ler_wpM2r ?sqr_ge0.
    have hY : (n%:R*k)^+2<=c^+2 by rewrite (ler_sqr (mulr_ge0 hN0 hk) hc).
    have hProd := ler_wpM2r hH (ler_wpM2l (ler0n R 4) (le_trans hX hY)).
    nra.
  rewrite -(ler_sqr hz0 (mulr_ge0 (mulr_ge0 (ler0n R 2) hc) hh0)) hZ.
  exact: le_trans hStep hQ.
Qed.
