(** Giusti (2003), Theorem 3.7, p. 92. Identify the integral along
    the i-th coordinate and the integral over the remaining coordinates
    with Cartesian Fubini, using an orthogonal permutation of coordinates. *)
From HB Require Import structures.
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  EuclideanCoordinateSplit EuclideanCoordinateTopology EuclideanLebesgueDimensions EuclideanLebesgueLinear
  FiniteCoordinates OrthogonalMaps MeasureUP MeasureIntegralUP MeasureIntegralGraphEquivalence
  SummableRealFunctionUP LebesgueScalarMeasure MeasurePushforward InjectivePushforwardIntegral
  CompactSupportFunctionUP DaniellSpacePushforward ProperMapUP.
From Giusti2003 Require Import SobolevOmittedCoordinate SobolevCompactCoordinateIntegral.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SobolevCoordinateMarginal.
Variables (R : realType) (n : nat).
Local Notation m := (n.+1).
Local Notation V := (R_n R m).
Local Notation dot := (@euclidean_inner_product R m).
Local Notation E n := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Leb n := (@euclidean_lebesgue_measure R n).
Local Notation hLeb n := (@euclidean_lebesgue_is_measure R n).
Local Notation L1 := (@lebesgue_scalar_measure R).
Local Notation K T := (@compactly_supported_continuous_functions R T).
Local Notation I mu f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Variable i : 'I_m.

Local Definition to_head j : 'I_m := if unlift i j is Some l then lift ord0 l else ord0.
Local Definition from_head j : 'I_m := if unlift ord0 j is Some l then lift i l else i.

Local Lemma to_headK : cancel to_head from_head.
Proof.
move=> j; case: (unliftP i j)=> [l ->|->]; rewrite /to_head /from_head.
- by rewrite !liftK.
by rewrite !unlift_none.
Qed.
Local Lemma from_headK : cancel from_head to_head.
Proof.
move=> j; case: (unliftP ord0 j)=> [l ->|->]; rewrite /to_head /from_head.
- by rewrite !liftK.
by rewrite !unlift_none.
Qed.

Local Definition rearrange (x : V) : V := [ffun j : 'I_m => x (to_head j)].
Local Definition rearrange_inverse (x : V) : V := [ffun j : 'I_m => x (from_head j)].
Local Lemma rearrange_linear : linear rearrange.
Proof. by move=> a x y; apply/ffunP=> j; rewrite /rearrange !ffunE. Qed.
HB.instance Definition _ := GRing.isLinear.Build R V V *:%R rearrange rearrange_linear.
Local Notation Q := ([the {linear V -> V} of rearrange]).

Local Lemma rearrange_orthogonal : is_orthogonal_map dot dot Q.
Proof.
move=> x y; rewrite /euclidean_inner_product [RHS](reindex_onto to_head from_head); last by move=> j _; exact: from_headK.
rewrite /=.
under [in RHS]eq_bigl do rewrite to_headK eqxx.
by apply: eq_bigr=> j _; rewrite /rearrange !ffunE.
Qed.
Local Lemma rearrangeK : cancel rearrange rearrange_inverse.
Proof. by move=> x; apply/ffunP=> j; rewrite /rearrange /rearrange_inverse !ffunE from_headK. Qed.
Local Lemma rearrange_inverseK : cancel rearrange_inverse rearrange.
Proof. by move=> x; apply/ffunP=> j; rewrite /rearrange /rearrange_inverse !ffunE to_headK. Qed.

Local Lemma rearrange_continuous : continuous (rearrange : E m -> E m).
Proof.
apply: euclidean_map_continuous=> j.
have e : (fun x : E m => rearrange x j) = fun x : E m => x (to_head j).
  by apply: funext=> x; rewrite /rearrange ffunE.
by rewrite e; exact: euclidean_coordinate_continuous.
Qed.
Local Lemma rearrange_inverse_continuous : continuous (rearrange_inverse : E m -> E m).
Proof.
apply: euclidean_map_continuous=> j.
have e : (fun x : E m => rearrange_inverse x j) = fun x : E m => x (from_head j).
  by apply: funext=> x; rewrite /rearrange_inverse ffunE.
by rewrite e; exact: euclidean_coordinate_continuous.
Qed.

Local Lemma rearrange_proper : is_proper_map (rearrange : E m -> E m).
Proof.
move=> C hC.
have e : (rearrange : E m -> E m) @^-1` C = rearrange_inverse @` C.
  apply/seteqP; split=> x.
  - move=> hx; exists (rearrange x); first exact hx.
    exact: rearrangeK.
  move=> [y hy <-]; change (C (rearrange (rearrange_inverse y))); by rewrite rearrange_inverseK.
rewrite e.
exact: continuous_compact (continuous_subspaceT rearrange_inverse_continuous) hC.
Qed.

Local Lemma rearrange_join (z : E n) (t : R) :
  rearrange (@euclidean_join R n (z,t)) = @giusti_3_3_insert_coordinate R n i z t.
Proof.
apply/ffunP=> j.
case: (unliftP i j)=> [l ->|->].
- rewrite /rearrange /giusti_3_3_insert_coordinate !ffunE /to_head liftK.
  by rewrite liftK lift_eqF addr0.
rewrite /rearrange /giusti_3_3_insert_coordinate !ffunE /to_head unlift_none.
by rewrite unlift_none eqxx add0r.
Qed.

Theorem giusti_3_7_compact_coordinate_marginal (f : E m -> R) : K (E m) f ->
  exists g : E n -> R, K (E n) g /\
    (forall x, I L1 (fun t => f (@giusti_3_3_insert_coordinate R n i x t)) (g x)) /\
    forall a, I (Leb m) f a -> I (Leb n) g a.
Proof.
move=> hf.
pose F x := f (rearrange x).
have hFK : K (E m) F := @compactly_supported_compose R (E m) (E m) rearrange
  rearrange_continuous rearrange_proper f hf.
have [g [hK [hG hOuter]]] := @giusti_3_3_compact_head_integral R n F hFK.
exists g; split=> //; split.
- move=> x; have h := hG x.
  apply: (@measure_integral_graph_equivalent R R L1 _ _ _ _ h)=> t y.
  by rewrite !real_total_integrand_graph /F rearrange_join.
move=> a ha; apply: hOuter.
have hPush : measure_pushforward (rearrange : E m -> E m) (Leb m) = Leb m.
  by apply: funext=> S; exact: (@euclidean_orthogonal_pushforward R m Q rearrange_orthogonal S).
have h := @injective_pushforward_integral_iff R (E m) (E m) (Leb m) (hLeb m) rearrange
  (real_total_integrand f) (can_inj rearrangeK) a%:E.
rewrite hPush in h.
exact: (measure_integral_graph_equivalent (fun x y => iff_refl _) (h.2 ha)).
Qed.
End SobolevCoordinateMarginal.
