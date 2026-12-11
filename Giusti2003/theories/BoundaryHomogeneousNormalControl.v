(** Giusti (2003), section 10.2, equations (10.18) and (10.26).
    Recover a bound for the normal-normal entry from the other
    entries by applying the inverse normal symbol. The same bound
    applies to a difference of two Hessians satisfying (10.18). *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal ring.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  EuclideanHomInnerCharts FiniteCoordinates SphereIntegralParametric InnerNorm HilbertFormCompactness
  SymmetricForms SymmetricOperatorNorm EllipticSystemForms EllipticSymbolOperator EllipticRankOneBounds
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP MeasureIntegralComparison
  SummableRealFunctionUP SummableRealArithmetic.
From Giusti2003 Require Import BoundaryNormalBlock BoundaryNormalEstimate BoundaryNormalLoadBound
  BoundaryNormalSecondEstimate.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryHomogeneousNormalControl.
Variables (R : realType) (S : choiceType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NY := (inner_norm hY).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation e := (@coordinate_basis R m ord0).
Local Notation norm := (symmetric_operator_norm GH.1 (fun z : R^o => `|z|)).
Variables (A : S_m H R^o 2) (c M : R) (W : 'I_m -> 'I_m -> S -> Y).
Hypotheses (hM : 0 <= M) (hA : (norm A <= M%:E)%E) (hStrong : is_strong_ellipticity_bound A c).
Local Notation coeff := (elliptic_coefficient A).
Local Notation rhs := (@giusti_10_3_normal_equation_rhs R S n k (fun _ => A) W (fun _ => 0)).
Local Notation Q := (@giusti_10_3_tangential_second_square R S n k W).
Local Notation w_count := (((n * k + n * m * k)%N)%:R : R).
Local Notation C := (c^-1*(k%:R*(w_count*M))).
Local Notation homogeneous x := (forall j, \sum_(i < m) \sum_(l < m) \sum_(b < k)
    coeff i j l b * W i l x b = 0).

Theorem giusti_10_18_normal_entry_square_control x : homogeneous x ->
  (NY (W ord0 ord0 x))^+2 <= C^+2*Q x.
Proof.
move=> hEq.
have hSymbol : elliptic_symbol A e (W ord0 ord0 x)=rhs x.
  apply/ffunP=> j.
  rewrite giusti_10_3_normal_symbol_coordinates /giusti_10_3_normal_equation_rhs ffunE.
  have h := hEq j.
  rewrite big_ord_recl in h.
  rewrite big_ord_recl /= -addrA in h.
  by rewrite !ffunE sub0r -(addr0_eq h) opprK.
pose corrected (_ : S) := [ffun j : 'I_k => (0:Y) j -
  (\sum_(i < m) \sum_(l < m) \sum_(b < k) (0:R)*(0:H) (@coordinate_basis R m l) b)].
have eLoad : corrected = fun _ => (0:Y).
  apply: funext=> y; apply/ffunP=> j.
  rewrite /corrected ffunE.
  have eZero : (\sum_(i < m) \sum_(l < m) \sum_(b < k) (0:R)*(0:H) (@coordinate_basis R m l) b)=0.
    by apply: big1=> i _; apply: big1=> l _; apply: big1=> b _; rewrite mul0r.
  by rewrite eZero subr0.
have hR := @giusti_10_3_normal_load_bound R S n k (fun _ => A) W (fun _ => 0) (fun _ => 0) (fun _ _ _ => 0)
  M 0 0 0 (Num.sqrt (Q x)) x hM (lexx _) (lexx _) (lexx _) (sqrtr_ge0 _) hA
  ltac:(by move=> j; rewrite ffunE normr0) ltac:(by move=> i j l b; rewrite normr0)
  ltac:(by move=> l b; rewrite hom_zeroE ffunE normr0)
  (fun i l b hi => @giusti_10_3_tangential_second_entry_bound R S n k W x i l b hi).
change (is_true (NY (@giusti_10_3_normal_equation_rhs R S n k (fun _ => A) W corrected x) <=
  k%:R*(0+(((m * m * k)%N)%:R)*(0*0)+w_count*(M*Num.sqrt (Q x))))) in hR.
rewrite eLoad !mul0r !mulr0 !add0r !mulrA in hR.
have [_ [_ [J [hJ [_ hInv]]]]] := @federer_5_2_11_symbol_unit R m k A M c hA hStrong e
  (@coordinate_basis_inner_norm R m ord0).
have hN := hInv (elliptic_symbol A e (W ord0 ord0 x)).
rewrite hJ hSymbol in hN.
have hc0 : 0 <= c^-1 by rewrite invr_ge0; exact: ltW hStrong.1.
have hB := le_trans hN (@ler_wpM2l R c^-1 hc0 _ _ hR).
have eC : c^-1*(k%:R*w_count*M*Num.sqrt (Q x)) = C*Num.sqrt (Q x) by ring.
rewrite eC in hB.
have hQ0 := @giusti_10_3_tangential_second_square_nonnegative R S n k W x.
rewrite -[Q x](sqr_sqrtr hQ0) -exprMn.
by rewrite (ler_sqr (inner_norm_nonnegative hY _) (le_trans (inner_norm_nonnegative hY _) hB)).
Qed.

Variable mu : set S -> \bar R.
Hypothesis hm : is_measure mu.
Local Notation Int f a := (is_measure_integral mu (real_total_integrand f) a%:E).

Theorem giusti_10_26_normal_entry_moment_control a b :
  measure_almost_everywhere mu [set x | homogeneous x] ->
  Int (fun x => (NY (W ord0 ord0 x))^+2) a -> Int Q b -> a <= C^+2*b.
Proof.
move=> hEq hA0 hB.
have hScale := @real_total_integral_scale R S mu hm _ _ (C^+2) hB.
rewrite -lee_fin.
apply: (@measure_integral_monotone R S mu hm _ _ _ _ hA0 hScale).
apply: (@measure_almost_everywhere_mono R S mu hm _ _ _ hEq)=> x hx.
exists ((NY (W ord0 ord0 x))^+2)%:E,(C^+2*Q x)%:E.
rewrite !real_total_integrand_graph; split=> //; split=> //; rewrite lee_fin.
exact: giusti_10_18_normal_entry_square_control hx.
Qed.
End BoundaryHomogeneousNormalControl.
