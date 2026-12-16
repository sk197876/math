(** OpenAI (2026), Lemmas 2.2–2.3, blueprint lt:new-nearest.
    Differentiate the normality equation over the centre itself. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric InnerNearestUP HilbertFormCompactness RealNormUP
  NormDifferentialUP NormClassOneUP NormRegularity NormMetric NormMetricScaleContinuity
  MetricSubsetBackground EuclideanBundleUP EuclideanBlockLinearMaps EuclideanSubmanifoldUP
  TangentConeUP NormalConeUP FiniteCoordinates NormFiniteLinearBound NormClassZeroComposition
  NormClassOneFiniteAssembly NormRegularityOperations NormBoundedLinearTopology.
From Federer1959 Require Import NearestPointDisplacements NearestPointNormal NearestPointContinuity
  NearestPointNormalGraph.
From Allard Require Import AllardFiniteSecondFundamentalForm.
From MK2 Require Import HeightNormalGraphClass
  ShapeOperatorContraction NormalBundleAddition.
From Federer Require Import EuclideanHomOperator NormDifferentialLocal
  PartialFunctionUP CriticalRelativeDifferentialLaws TangentConeBasic
  TangentOpenDomain TangentDifferentialImage HomSpaceTopology InnerProductUP
  InnerProductLaws HomOperatorNorm.
From Allard Require Import AllardFiniteTangentProjector AllardFiniteTangentProjectorClass
  AllardFiniteMeanCurvature AllardOrthogonalProjectors AllardGrassmann.
From MK2 Require Import HeightNearestClass HeightNearestIdentity HeightNearestCalculus
  HeightCurvatureSecondForm HeightShapeOperator HeightShapePairing HeightCurvatureBound.
From OpenAI2026aer Require Import ShapeTrace ShapeInverse.
From OpenAI2026aer Require Import NearestTube.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NearestDifferential.
Variables (R : realType) (n m : nat).
Local Notation V := (R_n R n).
Local Notation Z := (R_n R (n+n)).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation B := (@euclidean_inner_product R n).
Local Notation X := (inner_metric_space hB).
Local Notation XZ := (inner_metric_space (@euclidean_inner_productP R (n+n))).
Local Notation N := (inner_norm hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation NZ := (inner_norm (@euclidean_inner_productP R (n+n))).
Local Notation GZ := (inner_norm_real_norm (@euclidean_inner_productP R (n+n))).
Local Notation pi := (@federer1959_nearest_point R n).
Local Notation Unp := (@federer1959_unp R n).
Local Notation H := (Hom V V).
Local Notation ON := (@euclidean_operator_norm R n n).
Local Notation GO := (@euclidean_operator_norm_is_norm R n n).
Local Notation Tan M z := (norm_tangent_cone N M z).
Local Notation Nor M z := (inner_normal_cone N B M z).
Local Notation sf := (@mk2_second_fundamental_form_norm R n).

Variables (S U : set X) (k : R).
Local Notation C := (closure S).
Local Notation p := (pi C).
Local Notation g := (@federer1959_nearest_normal_graph R n C).
Local Notation tau := (@allard_finite_tangent_projector R n m S).
Local Notation dt := (@mk2_height_tangent_projector_differential R n m S).
Local Notation Id := (hom_of_linear (linear_id V)).
Hypothesis tube : @aer_nearest_tube R n m S U k.
Local Notation surface := (aer_tube_manifold tube).
Variable q : V.
Hypothesis uq : U q.
Local Notation y := (p q).
Local Notation z := (q-p q).
Local Notation sy := (aer_tube_range tube uq).
Local Notation plane := (@aer_tangent_plane R n m S y surface sy).
Variable D : H.
Hypothesis diff : has_norm_differential N N U p q D.

(** Source for [aer_nearest_tangent]: blueprint lt:new-nearest,
    item:lt:np:differential, by Federer (1969), 3.1.22, p. 236. *)
Lemma aer_nearest_tangent (u : V) : Tan S y (D u).
Proof.
have ht : norm_tangent_cone N U q u.
  by rewrite (norm_tangent_open_domain GN (norm_differential_interior diff)).
have image := @norm_differential_tangent_image R V V N N GN GN U U p q D diff u ht.
apply: norm_tangent_mono _ image=> _ [a [ua _] <-].
exact (aer_tube_range tube ua).
Qed.

(** Source for [aer_nearest_identity]: blueprint lt:new-nearest,
    item:lt:np:differential. Differentiate the product of the
    tangent projector and the normal displacement. The relative
    derivative d acts on the tangent vector D u. *)
Lemma aer_nearest_identity (d : partial_function V H) (E : Hom V H) :
  partial_function_graph dt y d ->
  (forall v, partial_function_graph d (tau y v) (E v)) ->
  forall u, D u = tau y u + E (D u) z.
Proof.
move=> hd eval u.
have [W [F [wy [smooth agree]]]] :=
  @allard_finite_tangent_projector_class_one R n m S surface y sy.
have [DF dF] := (@norm_class_firstP R V H N ON GN GO W F).1 smooth.
have field := norm_class_one_differential dF wy.
have [dp dp1] := (@norm_class_firstP R V V N N GN GN U p).1 (aer_nearest_class_one tube).1.
pose A := [set a : V | U a /\ W (p a)].
have aq : A q := conj uq wy.
have interior := @norm_class_zero_composite_interior R V V H N N ON U W p F
  (norm_class_one_zero dp1) (norm_class_one_zero dF) q aq.
have localD := @norm_differential_restrict R V V N N U A p q D (fun a ha=>ha.1) interior diff.
have localZ := @mk2_height_displacement_differential R n C A q D localD.
have zero a (ha : A a) : F (p a) (a - p a) = 0.
  have sp := aer_tube_range tube ha.1.
  rewrite -(agree _ sp ha.2).2.
  exact: (@mk2_height_normal_in_projector_kernel R n m S (p a) _ surface sp
    (aer_tube_normal tube ha.1)).
have eqn := @mk2_height_differential_normality R n A W p (fun a => a-p a)
  F q D (Id-D) (DF y) (fun a ha=>ha.2) zero localD localZ field u.
have [d' [hd' rule]] := @critical_relative_differential_from_extension R V H N ON
  GN GO W S F tau y (DF y) sy (fun a sa wa => (agree a sa wa).2) field.
have eqd : d'=d := partial_function_single_valued hd' hd.
have fixD : tau y (D u) = D u := height_projector_fixed surface sy (aer_nearest_tangent u).
have value := eval (D u); rewrite fixD -eqd in value.
have atD : DF y (D u) = E (D u) := ((rule _ _).1 value).2.
rewrite -(agree _ sy wy).2 (linB (hom_eval_linear u)) hom_of_linearE
  (linB (hom_linear (tau y))) fixD atD in eqn.
have eq' := congr1 (fun v : V => v + D u) eqn.
rewrite add0r addrAC subrK in eq'.
exact: esym eq'.
Qed.
(** Source for [aer_tube_form_norm]: blueprint st:setting,
    eq:st:curvature. The norm is the supremum of the values
    on pairs of unit tangent vectors, with zero adjoined. *)
Lemma aer_tube_form_norm (b : V -> V -> V) :
  @is_local_second_fundamental_form R n S y b ->
  let c := fine (sf (Tan S y) b) in
  0 <= c <= k /\ sf (Tan S y) b = c%:E.
Proof.
move=> form c.
have le := aer_tube_form tube sy form.
have ge : (0 <= sf (Tan S y) b)%E by apply: ereal_sup_ubound; left.
have fin : sf (Tan S y) b \is a fin_num.
  rewrite (ge0_fin_numE ge); exact: le_lt_trans le (ltry _).
have eqn : sf (Tan S y) b = c%:E := esym (fineK fin).
by rewrite eqn lee_fin in le ge; split=> //; apply/andP; split.
Qed.

(** Source for [aer_nearest_differential]: blueprint lt:new-nearest,
    item:lt:np:differential. Construct the shape operator from the
    relative differential of the tangent projector. Inverting the
    identity minus that operator gives the derivative of p. *)
Theorem aer_nearest_differential (b : V -> V -> V) :
  @is_local_second_fundamental_form R n S y b ->
  exists A L : H,
    [ /\ forall v, tau y (A v) = A v,
      forall v, A (tau y v) = A v,
      forall v w, B (A v) w = B v (A w),
      forall v w, B (A v) w = B (b (tau y v) (tau y w)) z &
      [ /\ ON A <= fine (sf (Tan S y) b) * N z,
        2*ON A <= 1, cancel (Id-A) L, cancel L (Id-A) &
        D = hom_comp L (tau y) ] ].
Proof.
move=> form.
have normal := aer_tube_normal tube uq.
have [d [E [A [hd [eval [action [tangent [pair bound]]]]]]]] :=
  @mk2_height_normal_shape_operator R n m S y z b surface sy normal form.
have [_ [sym fixed]] :=
  @mk2_height_shape_pairing R n m S y z b d E A surface sy normal form hd
    (fun u => conj (eval u) (action u)).
have horizontal v : tau y (A v) = A v := height_projector_fixed surface sy (tangent v).
have [/andP [c0 ck] norm] := aer_tube_form_norm form.
rewrite norm -EFinM lee_fin in bound.
have small : 2*ON A <= 1.
  have le := le_trans bound (ler_wpM2r (inner_norm_nonnegative hB z) ck).
  have thin := aer_tube_thin tube uq; by lra.
have [L [inv inv']] := aer_shape_inverse small.
exists A, L; split=> //; split=> //.
apply: hom_ext=> v.
have identity : D v = tau y v + A (D v).
  by rewrite action; exact (@aer_nearest_identity d E hd eval v).
have applyD : (Id-A) (D v) = tau y v.
  rewrite (linB (hom_eval_linear _)) hom_of_linearE.
  change (D v-A (D v)=tau y v).
  by rewrite [in X in X - _ = _]identity addrK.
by rewrite hom_compE -applyD inv.
Qed.
(** Source for [aer_nearest_norm]: blueprint lt:new-nearest,
    item:lt:np:differential. The projection is a contraction and
    the inverse has norm at most two. *)
Theorem aer_nearest_norm : ON D <= 2.
Proof.
have [b form] := @allard_2_5_1_local_second_fundamental_form R n m S y surface sy.
have [A [L [_ _ _ _ [_ small _ inv' formula]]]] := aer_nearest_differential form.
have [_ upper _] := @aer_shape_inverse_norms R n A small L inv'.
have pr := @allard_finite_tangent_projector_rank R n m S 2%N y isT surface sy.
apply: (@hom_operator_norm_least R V V B B hB hB n _ (@coordinate_basisP R n)).
  exact: ler0n.
move=> v; rewrite formula hom_compE.
apply: (le_trans (hom_operator_norm_bound hB hB (@coordinate_basisP R n) L _)).
have L0 : 0 <= ON L by exact: hom_operator_norm_nonnegative.
apply: ler_pM L0 (inner_norm_nonnegative hB _) upper _.
rewrite -(ler_sqr (inner_norm_nonnegative hB _) (inner_norm_nonnegative hB _)).
have low := inner_nonnegative hB (v-tau y v).
rewrite (bilBl (inner_bilinear hB)) !(bilBr (inner_bilinear hB))
  (allard_2_3_1 pr) (orthogonal_projector_symmetric pr) subrr subr0 in low.
by rewrite (allard_2_3_2 pr) inner_norm_sqr (orthogonal_projector_symmetric pr) -subr_ge0.
Qed.
End NearestDifferential.
