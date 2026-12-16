(** MK2, Lemma 7.6. Assemble the classical representatives
    of the coordinate functions and identify their actual gradient. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets cardinality reals constructive_ereal ereal topology lra.
From Federer Require Import RegularityHomColumns EuclideanLebesgueHaar RealPower GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  InnerNorm InnerNormedTopology InnerMetric HilbertFormCompactness Hom
  RealNormUP NormMetric NormDifferentialUP NormClassOneUP NormRegularity
  NormClassHigherLocal NormClassHigherDerivative NormClassHigherRestriction
  NormClassZeroScalarProduct NormOpenDomainLaws
  EuclideanLebesgueDimensions FiniteCoordinates EllipticRadiusCutoff CompactSupportFunctionUP
  MeasureUP MeasureRestriction RestrictedApproximateTangent MeasureAlmostUP MeasureAlmostBasic
  AdmissibleDeformationRectifiableRestriction PartialFunctionBasic
  MeasureLpAlmostEquality TotalScalarLpUP.
From GT2001 Require Import SobolevTraceGradientApproximation WeakDerivative
  PotentialMorreyMollification.
From Giusti2003 Require Import BoundaryWeakDerivativeRestriction
  BoundaryWeakDerivativeAgreement SobolevContinuousWeakDerivative.
From Federer Require Import RealPower.
From GT2001 Require Import PotentialMorreyWeakLocal.
From Federer Require Import SphereIntegralParametric EuclideanCoordinateTopology.
From Giusti2003 Require Import DirichletGradientAssembly.
From Menne2013 Require Import InteriorClassicalVectorAssembly.
From MK2 Require Import AreaSobolevContinuousCoordinates.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AreaSobolevContinuousVector.
Variables (R : realType) (m k : nat).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation X := (R_n R m).
Local Notation T := (inner_metric_space hX).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation XT := (real_norm_metric_space GX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation B a r := [set x : T | NX (x-a) < r].
Local Notation hB a r := (@gt_ball_norm_domain_interior R m a r).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation mu W := (measure_restrict Leb W).
Local Notation hm W := (measure_restrict_is_measure hLeb W).
Local Notation L W p := (total_scalar_lp (mu W) p%:E).
Local Notation C0 W f := (norm_class_zero NX NS W f).
Local Notation C1 W f D := (is_norm_class_one_field NX NS W f D).
Local Notation Weak a r i := (has_weak_derivative (hB a r) (gt_one_coordinate_multiindex i)).
Local Notation ex := (@coordinate_basis R m).

Local Notation Y := (R_n R k).
Local Notation Fld := (Hom X Y).
Local Notation NY := (inner_norm (@euclidean_inner_productP R k)).
Local Notation I := [the finType of ('I_m * 'I_k)%type].
Theorem mk2_7_6_holder_weak_hessian_vector (a : T) (s r p : R)
    (u : X -> Y) (F : X -> Fld) (w : 'I_m -> 'I_k -> 'I_m -> X -> R^o) :
  (0 < m)%N -> m%:R < p -> 0 < s -> s < r ->
  (forall j, L (B a r) (2:R) (fun x => u x j)) ->
  (forall i j, L (B a r) (2:R) (fun x => F x (ex i) j) /\
    Weak a r i (fun x => u x j) (fun x => F x (ex i) j)) ->
  (forall i j e, L (B a r) p (w i j e) /\
    Weak a r e (fun x => F x (ex i) j) (w i j e)) ->
  exists (v : X -> Y) (D : X -> Fld),
    is_norm_class_one_field NX NY (B a s) v D /\
    measure_almost_everywhere (mu (B a s)) [set x : T | v x=u x] /\
    measure_almost_everywhere (mu (B a s)) [set x : T | D x=F x] /\
    exists C, 0 <= C /\ forall x y, B a (s/2) x -> B a (s/2) y ->
       inner_norm (@euclidean_hom_inner_productP R m k) (D x-D y) <=
         C*real_power (NX (x-y)) (1-m%:R/p).
Proof.
move=> hm0 hmP hs hsr hu hF hW.
pose U := B a s.
have hChoice j : exists q : (X -> R^o)*(X -> Hom X R^o),
    C1 U q.1 q.2 /\
    measure_almost_everywhere (mu U) [set x : T | q.1 x=u x j] /\
    (forall i, measure_almost_everywhere (mu U) [set x : T | q.2 x (ex i)=F x (ex i) j]) /\
    forall i, exists A, 0 <= A /\ forall x y, B a (s/2) x -> B a (s/2) y ->
      `|q.2 x (ex i)-q.2 y (ex i)| <= A*real_power (NX (x-y)) (1-m%:R/p).
  have [v [D h]] := @mk2_7_6_holder_weak_hessian_coordinate R m a s r p
    (fun x => u x j) (fun i x => F x (ex i) j) (fun i => w i j) hm0 hmP hs hsr
    (hu j) (fun i => hF i j) (fun i e => hW i j e).
  by exists (v,D).
have [q hQ] := choice hChoice.
pose v x := [ffun j : 'I_k => (q j).1 x].
pose D x := @giusti_10_61_assemble_gradient R m k (fun i j => (q j).2 x (ex i)).
have hD := @menne_3_4_classical_approximation_assembled_gradient R m k U (hB a s)
  (fun j => (q j).1) (fun j => (q j).2) (fun j => (hQ j).1).
exists v,D; split; first exact hD.
split.
- have hAll := @measure_almost_everywhere_countable R T [the choiceType of 'I_k] (mu U) (hm U) setT
    (fun j => [set x : T | (q j).1 x=u x j])
    (finite_set_countable (@finite_finset _ setT)) (fun j _ => (hQ j).2.1).
  apply: (@measure_almost_everywhere_mono R T (mu U) (hm U) _ _ _ hAll)=> x hx.
  change (v x=u x).
  apply/ffunP=> j.
  by rewrite /v ffunE; exact: hx _ Logic.I.
split.
  have hAll := @measure_almost_everywhere_countable R T I (mu U) (hm U) setT
      (fun j => [set x : T | (q j.2).2 x (ex j.1)=F x (ex j.1) j.2])
      (finite_set_countable (@finite_finset I setT)) (fun j _ => (hQ j.2).2.2.1 j.1).
  apply: (@measure_almost_everywhere_mono R T (mu U) (hm U) _ _ _ hAll)=> x hx.
  change (D x=F x).
  apply: hom_ext=> z.
  rewrite -{1 2}(euclidean_coordinate_expansion z) -!hom_as_linearE !linear_sum.
  apply: eq_bigr=> i _; rewrite !linearZ !hom_as_linearE.
  congr (_*: _); apply/ffunP=> j.
  by rewrite /D giusti_10_61_assembled_gradientE; exact: hx (i,j) Logic.I.
have [A hA] := choice (fun j : I => (hQ j.2).2.2.2 j.1).
exists (\sum_(j : I) A j); split.
  by apply: sumr_ge0=> j _; exact: (hA j).1.
move=> x y hx hy.
apply: le_trans (regularity_hom_norm_columns (D x-D y)) _.
pose d := real_power (NX (x-y)) (1-m%:R/p).
have eSum : (\sum_(q : I) A q)*d = \sum_(i < m) \sum_(j < k) A (i,j)*d.
  rewrite big_distrl pair_bigA.
  by apply: eq_bigr=> [[i j]] _.
rewrite -/d eSum.
apply: ler_sum=> i _.
rewrite -(@inner_norm_topologyE R Y _ (@euclidean_inner_productP R k)).
apply: le_trans (euclidean_norm_coordinate_sum _) _.
apply: ler_sum=> j _.
rewrite -(scaleN1r (D y)) hom_addE hom_scaleE scaleN1r !ffunE /D !giusti_10_61_assembled_gradientE.
exact ((hA (i,j)).2 x y hx hy).
Qed.
Theorem mk2_7_6_continuous_weak_hessian_vector (a : T) (s r p : R)
    (u : X -> Y) (F : X -> Fld) (w : 'I_m -> 'I_k -> 'I_m -> X -> R^o) :
  (0 < m)%N -> m%:R < p -> 0 < s -> s < r ->
  (forall j, L (B a r) (2:R) (fun x => u x j)) ->
  (forall i j, L (B a r) (2:R) (fun x => F x (ex i) j) /\
    Weak a r i (fun x => u x j) (fun x => F x (ex i) j)) ->
  (forall i j e, L (B a r) p (w i j e) /\
    Weak a r e (fun x => F x (ex i) j) (w i j e)) ->
  exists (v : X -> Y) (D : X -> Fld),
    is_norm_class_one_field NX NY (B a s) v D /\
    measure_almost_everywhere (mu (B a s)) [set x : T | v x=u x] /\
    measure_almost_everywhere (mu (B a s)) [set x : T | D x=F x].
Proof.
move=> hm hp hs hsr hu hF hw.
have [v [D [hv [hRep [hD _]]]]] := @mk2_7_6_holder_weak_hessian_vector
  a s r p u F w hm hp hs hsr hu hF hw.
by exists v,D.
Qed.
End AreaSobolevContinuousVector.
