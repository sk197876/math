(** MK2, Lemma 7.6. The coordinate test approximants of the
    Dirichlet class converge in the full vector Sobolev norm. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal bigop lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions FiniteCoordinates Hom InnerMetric InnerNorm HilbertFormCompactness
  RealNormUP NormDifferentialUP Distributions DistributionIteratedDerivative
  SymmetricMonomialTuples CurrentMapDifferential MeasureUP MeasureRestriction MeasureIntegralUP
  RestrictedIntegralIdentity MeasureSubsetIntegral MeasureAlmostUP MeasureAlmostBasic AdmissibleDeformationRectifiableRestriction
  SummableRealFunctionUP SummableIncreasingLimits EllipticFiniteTestIntegrals
  ExtendedRealOrderLimit RealErrorOrderLimit MeasureAlmostEquality MeasureLpAlmostEquality
  TotalScalarLpUP TotalScalarLpFiniteSeminorm TotalScalarLpLattice TotalScalarLpAlmostEquality
  TotalScalarLpNormLaws UniformEllipticCoefficients.
From GT2001 Require Import SobolevTraceGradientApproximation WeakDerivative
  SobolevGradientLength SobolevCompactTestLp.
From Giusti2003 Require Import DirichletEuclideanMeasurability.
From MK2 Require Import VectorSobolevTrace DirichletGradientLength
  DirichletWeakGradientCoordinates DirichletVectorTestAssembly.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletVectorTrace.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NH := (inner_norm hH).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation T := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation ex := (@coordinate_basis R m).
Variable U : set X.
Hypotheses (hU : forall x, U x -> norm_domain_interior NX U x)
  (hM : measure_measurable Leb (U : set T)).
Local Notation mu := (measure_restrict Leb (U : set T)).
Local Notation hm := (measure_restrict_is_measure hLeb (U : set T)).
Local Notation Test := (@distribution_test_space R X Y NX NY GX GY U hU).
Local Notation tv := (@distribution_test_value R X Y NX NY GX GY U hU).
Local Notation grad theta := (@current_map_differential R m k U (tv theta)).
Local Notation ST := (@distribution_test_space R X R^o NX NS GX GS U hU).
Local Notation sv := (@distribution_test_value R X R^o NX NS GX GS U hU).
Local Notation DS := (@distribution_smooth_space R X R^o NX NS GX GS U hU).
Local Notation ev := (@distribution_smooth_value R X R^o NX NS GX GS U hU).
Local Notation hS := (@distribution_smooth_laws R X R^o NX NS GX GS U hU).
Local Notation DD := (@distribution_smooth_derivatives R X R^o NX NS GX GS U hU).
Local Notation hD := (@distribution_smooth_derivative_laws R X R^o NX NS GX GS U hU).
Local Notation Q := (@distribution_test_iterated_derivative R X R^o NX NS GX GS U hU DS ev hS DD hD).
Local Notation diff i theta := (sv (Q (symmetric_monomial_tuple ex (gt_one_coordinate_multiindex i)) theta)).
Local Notation L := (total_scalar_lp mu (2:R)%:E).
Local Notation N := (finite_total_scalar_lp_norm mu (2:R)%:E).
Local Notation J := [the finType of ('I_m * 'I_k)%type].
Local Notation Lim z := (extended_order_limit (fun l => (z l)%:E) 0).

Local Lemma scalar_lp_equal_on_domain (f g : X -> R) : L f ->
  (forall x, U x -> f x=g x) -> L g /\ N f=N g.
Proof.
move=> hf he.
have hAE : measure_almost_everywhere mu [set x : T | f x=g x].
  apply: (@measure_almost_everywhere_mono R T mu hm _ _ _
    (@measure_restrict_almost_everywhere_set R T Leb hLeb U))=> x hx.
  exact: he x hx.
have hEq : measure_almost_equal mu (total_scalar_function f) (total_scalar_function g).
  apply: (@measure_almost_everywhere_mono R T mu hm _ _ _ hAE)=> x hx.
  by exists (g x); split.
have hLp := (@total_scalar_lp_finite_equivalence R T mu hm 2 _).1 hf.
have hg := (@total_scalar_lp_finite_equivalence R T mu hm 2 _).2
  (@measure_lp_function_almost_equal R T R^o NS GS mu hm 2 _ _ hLp hEq).
by split=> //; rewrite /finite_total_scalar_lp_norm (total_scalar_lp_norm_almost_equal hm hf hg hAE).
Qed.

Local Lemma vector_length_coordinate_bound (f : X -> Y) :
  (forall j, L (fun x => f x j)) ->
  L (fun x => NY (f x)) /\ N (fun x => NY (f x)) <= \sum_(j < k) N (fun x => f x j).
Proof.
move=> hF.
have hLp := @gt_sobolev_gradient_length_lp R T k mu hm 2 (ler1n R 2) f hF.
have [hSum hBound] := @mk2_6_11_absolute_coordinate_sum_lp R T [the finType of 'I_k] mu hm 2
  (ler1n R 2) _ hF.
split; first exact hLp.
apply: le_trans _ hBound.
apply: (@finite_total_scalar_lp_norm_order R T mu hm (2:R)%:E _ _ hLp hSum)=> x.
rewrite !ger0_norm ?inner_norm_nonnegative ?sumr_ge0 //.
exact: (@UniformEllipticCoefficients.euclidean_norm_coordinate_sum R k (f x)).
Qed.

Theorem mk2_7_6_vector_sobolev_of_coordinates (u : X -> Y) (F : X -> H) :
  (forall j, L (fun x => u x j)) ->
  (forall ij : J, L (fun x => F x (ex ij.1) ij.2) /\
    has_weak_derivative hU (gt_one_coordinate_multiindex ij.1)
      (fun x => u x ij.2) (fun x => F x (ex ij.1) ij.2)) ->
  @mk2_6_2_vector_w1p R m k U hU 2 u F.
Proof.
move=> hu hF.
have hUL := (vector_length_coordinate_bound hu).1.
have hFL := (@mk2_6_11_hilbert_gradient_norm_from_coordinates R m k mu hm 2
  (ler1n R 2) F (fun ij => (hF ij).1)).1.
split.
- by apply: (@giusti_10_61_euclidean_value_measurable R T k mu hm)=> j; exact: (hu j).2.1.
split.
- by apply: (@giusti_10_61_euclidean_gradient_measurable R T m k mu hm)=> ij; exact: (hF ij).1.2.1.
split; first exact hUL.
split; first exact hFL.
exact: (@mk2_7_6_vector_weak_gradient_of_coordinates R m k U hU hM u F (fun i j => (hF (i,j)).2)).
Qed.

Theorem mk2_7_6_vector_zero_trace_of_coordinates (u : X -> Y) (F : X -> H)
    (phi : nat -> 'I_k -> ST) :
  (forall j, L (fun x => u x j) /\ Lim (fun l => N (fun x => sv (phi l j) x-u x j))) ->
  (forall ij : J, L (fun x => F x (ex ij.1) ij.2) /\
    has_weak_derivative hU (gt_one_coordinate_multiindex ij.1)
      (fun x => u x ij.2) (fun x => F x (ex ij.1) ij.2) /\
    Lim (fun l => N (fun x => diff ij.1 (phi l ij.2) x-F x (ex ij.1) ij.2))) ->
  @mk2_6_16_vector_w1p_zero_trace R m k U hU 2 u F.
Proof.
move=> hU0 hF.
split.
- exact: (@mk2_7_6_vector_sobolev_of_coordinates u F (fun j => (hU0 j).1)
    (fun ij => conj (hF ij).1 (hF ij).2.1)).
move=> eps he.
pose c := (#|'I_k|%:R + #|J|%:R + 1 : R).
have hc : 0 < c by rewrite /c ltr_wpDl ?addr_ge0 ?ler0n.
pose b := eps/c.
have hb : 0 < b by rewrite /b divr_gt0.
have hSmallV j := @extended_finite_order_limit_error R _ 0 b (hU0 j).2 hb.
have hSmallF ij := @extended_finite_order_limit_error R _ 0 b (hF ij).2.2 hb.
have [p hP] := choice hSmallV.
have [q hQ] := choice hSmallF.
pose l := maxn (\max_j p j) (\max_ij q ij).
have hp j : (p j <= l)%N := leq_trans (leq_bigmax j) (leq_maxl _ _).
have hq ij : (q ij <= l)%N := leq_trans (leq_bigmax ij) (leq_maxr _ _).
have [theta [hV hG]] := @mk2_7_6_assemble_vector_dirichlet_test R m k U hU (phi l).
have hOne : (1:R) <= 2 := ler1n R 2.
have hTV j : L (fun x => tv theta x j).
  have e : (fun x => tv theta x j)=sv (phi l j) by apply: funext=> x; exact: hV.
  by rewrite e; exact: (@gt_7_24_smooth_test_lp R m U hU (phi l j) 2 hOne).
have hEqG (ij : J) : L (fun x => grad theta x (ex ij.1) ij.2).
  have hD := @gt_7_24_smooth_test_lp R m U hU (Q (symmetric_monomial_tuple ex
    (gt_one_coordinate_multiindex ij.1)) (phi l ij.2)) 2 hOne.
  have e x : U x -> diff ij.1 (phi l ij.2) x = grad theta x (ex ij.1) ij.2.
    by move=> hx; rewrite hG.
  have [hGij _] := @scalar_lp_equal_on_domain
    (diff ij.1 (phi l ij.2)) (fun x => grad theta x (ex ij.1) ij.2) hD e.
  exact hGij.
have hLo : forall f g, L f -> L g -> L (fun x => f x-g x) :=
  @total_scalar_lp_subtract R T mu hm (2:R)%:E.
have hVE j := hLo _ _ (hTV j) (hU0 j).1.
have hGE ij := hLo _ _ (hEqG ij) (hF ij).1.
have hVE' j : L (fun x => (tv theta x-u x) j).
  have e : (fun x => (tv theta x-u x) j)=(fun x => tv theta x j-u x j).
    by apply: funext=> x; rewrite !ffunE.
  by rewrite e; exact: hVE.
have [hVErr hVBound] := @vector_length_coordinate_bound (fun x => tv theta x-u x) hVE'.
have hGE' (ij : J) : L (fun x => (grad theta x-F x) (ex ij.1) ij.2).
  have e : (fun x => (grad theta x-F x) (ex ij.1) ij.2)=
      (fun x => grad theta x (ex ij.1) ij.2-F x (ex ij.1) ij.2).
    by apply: funext=> x; rewrite hom_addE !ffunE.
  by rewrite e; exact: hGE.
have [hGErr hGBound] := @mk2_6_11_hilbert_gradient_norm_from_coordinates R m k mu hm 2
  hOne (fun x => grad theta x-F x) hGE'.
exists theta; split; first exact: (@vector_length_coordinate_bound (tv theta) hTV).1.
split; first exact: (@mk2_6_11_hilbert_gradient_norm_from_coordinates R m k mu hm 2 hOne _ hEqG).1.
split; first exact hVErr.
split; first exact hGErr.
have hBV : N (fun x => NY (tv theta x-u x)) <= #|'I_k|%:R*b.
  rewrite mulr_natl -sumr_const.
  apply: le_trans hVBound _; apply: ler_sum=> j _.
  have e : (fun x => (tv theta x-u x) j)=(fun x => sv (phi l j) x-u x j).
    by apply: funext=> x; rewrite !ffunE hV.
  have h := hP j l (hp j).
  by rewrite e; apply: le_trans _ (ltW h); rewrite subr0 ler_norm.
have hBG : N (fun x => NH (grad theta x-F x)) <= #|J|%:R*b.
  rewrite mulr_natl -sumr_const.
  apply: le_trans hGBound _; apply: ler_sum=> ij _.
  have hGT := @gt_7_24_smooth_test_lp R m U hU
    (Q (symmetric_monomial_tuple ex (gt_one_coordinate_multiindex ij.1)) (phi l ij.2)) 2 hOne.
  have hEq : forall x, U x -> diff ij.1 (phi l ij.2) x-F x (ex ij.1) ij.2 =
      (grad theta x-F x) (ex ij.1) ij.2.
    by move=> x hx; rewrite hom_addE !ffunE hG.
  have e := (@scalar_lp_equal_on_domain _ _ (hLo _ _ hGT (hF ij).1) hEq).2.
  have h := hQ ij l (hq ij).
  by rewrite -e; apply: le_trans _ (ltW h); rewrite subr0 ler_norm.
apply: le_lt_trans (lerD hBV hBG) _.
have e : eps=c*b by rewrite /b mulrC divfK ?gt_eqF.
have h : #|'I_k|%:R*b+#|J|%:R*b < c*b.
  rewrite /c !mulrDl mul1r.
  rewrite -{1}[#|'I_k|%:R*b+#|J|%:R*b]addr0 ltrD2l.
  exact hb.
by rewrite e.
Qed.
End DirichletVectorTrace.
