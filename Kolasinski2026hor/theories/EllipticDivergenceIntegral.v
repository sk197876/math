(** MK2, Remark 6.4, p. 16. Integrate the classical coordinate
    divergence of the flux against the compact test. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  EuclideanRankOneInner FiniteCoordinates FieldCoordinateFunctional
  InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormMetric
  NormBoundedLinearTopology NormClassOneUP NormRegularity NormRegularityLinearMaps
  NormDifferentialUP NormDifferentialLocal NormClassOneLinearPostcompose
  CurrentMapDifferential EuclideanLebesgueDimensions MeasureUP
  MeasureIntegralUP MeasureSubsetIntegral RealSubsetIntegralGraph
  SummableRealFunctionUP EllipticFiniteTestIntegrals EllipticScalarTestValues
  EllipticTestGradient ClassOneWeakHarmonic RegularityByParts.
From MK2 Require Import EllipticCoordinates.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DivergenceIntegral.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation T := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hm := (@euclidean_lebesgue_is_measure R m).
Local Notation ex := (@coordinate_basis R m).
Local Notation ey := (@coordinate_basis R k).
Local Notation r1 i j := (@euclidean_rank_one_hom R m k (ex i) (ey j)).
Local Notation Pc := (@field_coordinate_functional R k).
Variables (U K : set X).
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Hypothesis hK : compact [set x : T | K x].
Hypothesis hKU : K `<=` U.
Variables (theta : X -> Y) (F : X -> Hom H R^o).
Local Notation grad := (@current_map_differential R m k U theta).
Local Notation flux i j := (fun x => F x (r1 i j)).
Variable DF : 'I_m -> 'I_k -> X -> Hom X R^o.
Local Notation dt i j x := (DF i j x (ex i)).
Local Notation sumDiv x := (\sum_(j < k) ((\sum_(i < m) dt i j x) * theta x j)).
Local Notation Int f a := (is_measure_integral Leb (real_total_integrand f) a%:E).
Local Notation Sub f a := (is_measure_subset_integral Leb (U : set T) (real_total_integrand f) a%:E).

Theorem mk2_6_4_covector_divergence_integral :
  norm_class GX GY setT theta 1 -> (forall x, ~ K x -> theta x = 0) ->
  (forall i j, is_norm_class_one_field NX NS U (flux i j) (DF i j)) ->
  exists a : R, Sub (fun x : T => F x (grad x)) (- a) /\ Sub (fun x : T => sumDiv x) a.
Proof.
move=> hTheta hOff hF.
have [L hL] := (@norm_class_firstP R X Y NX NY GX GY setT theta).1 hTheta.
have hEq x : U x -> grad x = L x.
  move=> hx; apply: current_map_differential_unique.
  have hD : has_norm_differential NX NY setT theta x (L x).
    exact: (norm_class_one_differential hL (Logic.I : setT x)).
  exact (@norm_differential_restrict R X Y NX NY setT U theta x (L x)
    (fun _ _ => Logic.I) (@hU x hx) hD).
have hBound j : norm_bounded_linear NY NS (Pc j) := elliptic_coordinate_bounded R j.
have hFpc j : is_norm_class_one_field NX NS setT (fun x => Pc j (theta x))
    (fun x => hom_comp (Pc j) (L x)).
  exact: (@norm_class_one_linear_postcompose R X Y R^o NX NY NS GX GS
    setT theta L (Pc j) hL (hBound j)).
have hFirst i j : exists a : R,
    Int (fun x : T => flux i j x * (L x (ex i)) j) a /\
    Int (fun x : T => dt i j x * theta x j) (-a).
  have hOffj x : ~ K x -> Pc j (theta x) = 0.
    by move=> hx; rewrite hOff // linear0.
  have [c [hc hd]] := @regularity_by_parts R m U K hU hK hKU
    (flux i j) (fun x => Pc j (theta x)) (DF i j) (fun x => hom_comp (Pc j) (L x)) i
    (hF i j) (hFpc j) hOffj.
  exists c; split.
  - have hEqc : (fun x : T => flux i j x * hom_comp (Pc j) (L x) (ex i)) =
        (fun x : T => flux i j x * (L x (ex i)) j).
      by apply: funext=> x; rewrite hom_compE /field_coordinate_functional /=.
    by rewrite -hEqc.
  - have hEqd : (fun x : T => dt i j x * Pc j (theta x)) =
        (fun x : T => dt i j x * theta x j).
      by apply: funext=> x; rewrite /field_coordinate_functional /=.
    by rewrite -hEqd.
have hEach i : exists a : 'I_k -> R, forall j,
    Int (fun x : T => flux i j x * (L x (ex i)) j) (a j) /\
    Int (fun x : T => dt i j x * theta x j) (-a j).
  have [a ha] := choice (hFirst i); by exists a.
have [a hA] := choice hEach.
pose c := \sum_(i < m) \sum_(j < k) a i j.
have hc : Int (fun x : T => \sum_(i < m) \sum_(j < k) flux i j x * (L x (ex i)) j) c.
  apply: (@elliptic_finite_test_integrals_sum R T Leb hm [the finType of 'I_m])=> i.
  apply: (@elliptic_finite_test_integrals_sum R T Leb hm [the finType of 'I_k])=> j.
  exact: (hA i j).1.
have hDc : Int (fun x : T => \sum_(i < m) \sum_(j < k) dt i j x * theta x j) (-c).
  rewrite /c -sumrN; under eq_bigr do rewrite -sumrN.
  apply: (@elliptic_finite_test_integrals_sum R T Leb hm [the finType of 'I_m])=> i.
  apply: (@elliptic_finite_test_integrals_sum R T Leb hm [the finType of 'I_k])=> j.
  exact: (hA i j).2.
exists (-c); split.
- rewrite opprK.
  apply: (@real_subset_integral_total R T Leb (U : set T) _ _ c%:E _ _).2 hc.
  + move=> x hx; rewrite (hEq x hx) mk2_6_4_covector_components.
    by apply: eq_bigr=> i _; apply: eq_bigr=> j _; rewrite mulrC.
  move=> x hx.
  have hKx : ~ K x by move=> hxK; exact: hx (hKU hxK).
  have hZero : L x = 0.
    have h := @elliptic_test_gradient_support R m k theta K hK hOff x hKx.
    by rewrite (current_map_differential_unique (norm_class_one_differential hL Logic.I)) in h.
  apply: big1=> i _; apply: big1=> j _.
  by rewrite hZero hom_zeroE ffunE mulr0.
apply: (@real_subset_integral_total R T Leb (U : set T) _ _ (-c)%:E _ _).2 hDc.
- move=> x _; rewrite exchange_big.
  by apply: eq_bigr=> j _; rewrite big_distrl.
move=> x hx.
have hKx : ~ K x by move=> hxK; exact: hx (hKU hxK).
by rewrite hOff //; apply: big1=> i _; apply: big1=> j _; rewrite ffunE mulr0.
Qed.
End DivergenceIntegral.
