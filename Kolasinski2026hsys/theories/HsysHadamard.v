(** Kolasiński (2026), "Regularity for H-systems of bounded distortion",
    2.5 (lem:hadamard): the inequalities 2.5(1) |J(A)| <= n^(-n/2) |A|^n
    and 2.5(2) |A(v)| >= |J(A)| |A|^(1-n) |v| for A <> 0. *)
From mathcomp Require Import all_boot all_order all_algebra reals.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates Hom InnerNorm InnerProductUP HomInner OperatorNorm
  HomOperatorNorm EuclideanLinearMaps ExteriorNorm ExteriorHadamardBound
  EuclideanStiefelInnerSplitting LinearBasis OrthonormalFamilies
  FiniteArithmeticGeometricMean RealPower RealPowerNaturalHausdorff
  OrthonormalCapacityExtension OrthogonalInjectionSpaces FiniteBasisComparison.
From DPGPR Require Import DgprHomNorms.
From Kolasinski2026 Require Import HsysNotation.
From Kolasinski2026 Require Import HsysNotationFacts.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section Hadamard.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation Z := (R_n R n.+1).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation hZ := (@euclidean_inner_productP R n.+1).
Local Notation heX := (@coordinate_basisP R n).
Local Notation h2 := (euclidean_two_nonzero R).
Local Notation NX := (inner_norm hX).
Local Notation NZ := (inner_norm hZ).
Local Notation dotX := (@euclidean_inner_product R n).
Local Notation dotZ := (@euclidean_inner_product R n.+1).

(** Source for [hsys_J_le_prod]: Kolasiński (2026), proof of 2.5,
    Hadamard's inequality |J(A)| = |A v_1 wedge ... wedge A v_n| <= |A
    v_1| ... |A v_n|; Federer 1.7.5 ([exterior_product_norm_bound]). *)
Lemma hsys_J_le_prod (A : Hom X Z) (v : 'I_n -> X) :
  orthonormal_family dotX v -> NZ (hsys_J A) <= \prod_i NZ (A (v i)).
Proof.
move=> hv; rewrite (hsys_J_norm_orthonormal A hv).
exact: exterior_product_norm_bound.
Qed.

(** Source for [hsys_hom_norm_sqr_orthonormal]: Kolasiński (2026), proof
    of 2.5, |A v_1|^2 + ... + |A v_n|^2 = |A|^2; Federer 1.7.9, via
    [dgpr_hom_norm_sqr] of DPGPR. *)
Lemma hsys_hom_norm_sqr_orthonormal (A : Hom X Z) (v : 'I_n -> X) :
  is_basis v -> orthonormal_family dotX v ->
  hsys_hom_norm A ^+ 2 = \sum_i NZ (A (v i)) ^+ 2.
Proof.
move=> hb hv; rewrite hsys_hom_normE (dgpr_hom_norm_sqr hX hZ heX A hb hv).
by apply: eq_bigr => i _; rewrite inner_norm_sqr.
Qed.

(** Source for [hsys_hadamard_amgm]: Kolasiński (2026), 2.5(1), multiplied
    by n^(n/2): n^(n/2) |J(A)| <= |A|^n; the arithmetic and geometric mean
    inequality is [finite_arithmetic_geometric_mean] (Federer 2.4.13 and
    3.2.41). *)
Theorem hsys_hadamard_amgm (A : Hom X Z) :
  Num.sqrt n%:R ^+ n * NZ (hsys_J A) <= hsys_hom_norm A ^+ n.
Proof.
pose e := @coordinate_basis R n.
have ho : orthonormal_family dotX e :=
  @euclidean_coordinate_orthonormal_family R n.
have hJ := hsys_J_le_prod A ho.
pose a i := NZ (A (e i)).
have ha i : 0 <= a i by exact: inner_norm_nonnegative.
have [n0|hn] := posnP n.
  have hexp (r : R) : r ^+ n = 1 by rewrite n0 expr0.
  rewrite !hexp mul1r; apply: le_trans hJ _.
  have hI (i : 'I_n) : False.
    by have := ltn_ord i; rewrite [X in (_ < X)%N]n0.
  by rewrite big1 // => i; case: (hI i).
have hS : hsys_hom_norm A ^+ 2 = \sum_i a i ^+ 2.
  exact: hsys_hom_norm_sqr_orthonormal (@coordinate_basisP R n) ho.
have hamgm := finite_arithmetic_geometric_mean hn (fun i => sqr_ge0 (a i)).
have hP : 0 <= \prod_i a i ^+ 2 by apply: prodr_ge0 => i _; exact: sqr_ge0.
have hn0 : (0 : R) < n%:R by rewrite ltr0n.
have hS0 : 0 <= (\sum_i a i ^+ 2) / n%:R.
  by rewrite divr_ge0 ?ler0n ?sumr_ge0 // => i _; exact: sqr_ge0.
rewrite (real_power_le_root hP hS0) ?invr_gt0 // invrK in hamgm.
rewrite real_power_natural_exponent // in hamgm.
have hsq : 0 <= Num.sqrt n%:R ^+ n := exprn_ge0 _ (sqrtr_ge0 _).
have hprod : Num.sqrt n%:R ^+ n * \prod_i a i <= hsys_hom_norm A ^+ n.
  apply: dgpr_sqr_le; first exact: exprn_ge0 _ (inner_norm_nonnegative _ _).
  have e1 : (Num.sqrt n%:R ^+ n) ^+ 2 = n%:R ^+ n :> R.
    by rewrite -exprM mulnC exprM sqr_sqrtr ?ler0n.
  have e2 : (hsys_hom_norm A ^+ n) ^+ 2 = (hsys_hom_norm A ^+ 2) ^+ n.
    by rewrite -!exprM mulnC.
  rewrite exprMn e1 e2 -prodrXl hS.
  have := ler_wpM2l (exprn_ge0 n (ler0n R n)) hamgm.
  by rewrite expr_div_n mulrCA divff ?mulr1 // expf_neq0 // gt_eqF.
by apply: le_trans hprod; apply: ler_wpM2l.
Qed.

End Hadamard.

Section Hadamard2.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation Z := (R_n R n.+1).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation hZ := (@euclidean_inner_productP R n.+1).
Local Notation heX := (@coordinate_basisP R n).
Local Notation NX := (inner_norm hX).
Local Notation NZ := (inner_norm hZ).
Local Notation dotX := (@euclidean_inner_product R n).

(** Source for [hsys_hadamard_smallest_mul]: Kolasiński (2026), 2.5(2),
    multiplied out: |J(A)| |v| <= |A(v)| |A|^(n-1); valid also for A = 0.
    The orthonormal basis with v_1 = v/|v| is obtained by
    [orthonormal_capacity_extension] (Federer 1.7.3). *)
Lemma hsys_hadamard_smallest_mul (A : Hom X Z) (v : X) :
  NZ (hsys_J A) * NX v <= NZ (A v) * hsys_hom_norm A ^+ n.-1.
Proof.
have hA0 : 0 <= hsys_hom_norm A := inner_norm_nonnegative _ _.
have [->|hv] := eqVneq v 0.
  rewrite inner_norm0 mulr0; apply: mulr_ge0.
    exact: inner_norm_nonnegative.
  exact: exprn_ge0.
have hv0 : 0 < NX v by rewrite lt0r inner_norm_eq0 hv inner_norm_nonnegative.
pose w := (NX v)^-1 *: v.
have hw : dotX w w = 1.
  by rewrite -(inner_norm_sqr hX) inner_normZ ger0_norm ?invr_ge0 ?ltW //
    mulVf ?gt_eqF // expr1n.
have hn : (1 <= n)%N.
  case: (posnP n) => // n0; case/eqP: hv.
  move: v {hv0 w hw}; rewrite n0 => v; exact: coordinate_zero.
pose e1 := fun _ : 'I_1 => w.
have he1 : orthonormal_family dotX e1.
  by move=> i j; rewrite !ord1 eqxx.
have hind := finite_basis_independent heX.
have [d [hd hde]] := orthonormal_capacity_extension hX hind he1 hn.
pose i0 := widen_ord hn ord0.
have hJ := hsys_J_le_prod A hd.
rewrite (bigD1 i0) //= hde in hJ.
have hrest : \prod_(i | i != i0) NZ (A (d i)) <= hsys_hom_norm A ^+ n.-1.
  have hcard : #|[pred i : 'I_n | i != i0]| = n.-1.
    by rewrite cardC1 card_ord.
  rewrite -hcard -prodr_const; apply: ler_prod => i _.
  rewrite inner_norm_nonnegative /=.
  apply: le_trans (hsys_map_norm_le A (d i)) _.
  have hdi : NX (d i) = 1.
    by apply: inner_norm_value => //; rewrite hd eqxx expr1n.
  by rewrite hdi mulr1.
have hAw : NZ (A (e1 ord0)) = (NX v)^-1 * NZ (A v).
  by rewrite /e1 /w linearZ inner_normZ ger0_norm // invr_ge0 ltW.
rewrite hAw in hJ.
rewrite -ler_pdivlMr //.
have -> : NZ (A v) * hsys_hom_norm A ^+ n.-1 / NX v =
    (NX v)^-1 * NZ (A v) * hsys_hom_norm A ^+ n.-1 by rewrite mulrC mulrA.
apply: le_trans hJ _; apply: ler_wpM2l; last exact: hrest.
by apply: mulr_ge0; [rewrite invr_ge0 ltW | exact: inner_norm_nonnegative].
Qed.

(** Source for [hsys_hadamard_amgm_div]: Kolasiński (2026), 2.5(1):
    |J(A)| <= n^(-n/2) |A|^n, here for n > 0. *)
Lemma hsys_hadamard_amgm_div (A : Hom X Z) : (0 < n)%N ->
  NZ (hsys_J A) <= (Num.sqrt n%:R ^+ n)^-1 * hsys_hom_norm A ^+ n.
Proof.
move=> hn; have hs : 0 < Num.sqrt n%:R ^+ n :> R.
  by rewrite exprn_gt0 // sqrtr_gt0 ltr0n.
rewrite -(ler_pM2l hs) mulrA divff ?mul1r ?gt_eqF //.
exact: hsys_hadamard_amgm.
Qed.

(** Source for [hsys_hadamard_smallest]: Kolasiński (2026), 2.5(2):
    |A(v)| >= |J(A)| |A|^(1-n) |v| for v in R^n, provided A <> 0. *)
Lemma hsys_hadamard_smallest (A : Hom X Z) (v : X) : A != 0 ->
  NZ (hsys_J A) * (hsys_hom_norm A ^+ n.-1)^-1 * NX v <= NZ (A v).
Proof.
move=> hA; have hA0 : 0 < hsys_hom_norm A ^+ n.-1.
  by rewrite exprn_gt0 // lt0r inner_norm_eq0 hA inner_norm_nonnegative.
rewrite mulrAC ler_pdivrMr //; exact: hsys_hadamard_smallest_mul.
Qed.

End Hadamard2.
