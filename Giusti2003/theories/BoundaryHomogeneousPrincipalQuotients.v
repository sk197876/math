(** Giusti (2003), Theorem 10.5, p. 354, using (10.11).
    Specialise the tested quotient estimate to a homogeneous
    constant-coefficient equation to bound the principal cut-off
    quotient in the trace argument. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  FiniteCoordinates InnerMetric InnerNorm InnerProductUP HilbertFormCompactness RealNormUP NormMetric
  Hom NormHigherCurveDerivativeUP DifferenceQuotientBasics NormDifferentialUP NormClassOneUP
  NormRegularity CurrentMapDifferential EuclideanRankOneInner EuclideanCoordinateMetric
  EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralUniqueness MeasurableFunctionUP
  PartialFunctionBasic SummableRealFunctionUP VectorDaniellPairingMeasurability VectorDaniellHypotheses
  ExtendedRealOrderLimit EllipticSystemForms EllipticTestExtension EllipticL2 EllipticL2SquaredIntegral
  SymmetricForms SymmetricOperatorNorm RealMetricBackground BorelFunctionUP EuclideanAdditiveGroup.
From Giusti2003 Require Import BoundaryUniformVolumePatch.
From Federer Require Import MeasurableTotalBasic SummableRealArithmetic LatticeL1ApproximationLaws BorelFunctionBasic Bilinear.
From Giusti2003 Require Import BoundaryVolumePatchFromApproximation BoundarySupportShift.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryHomogeneousPrincipalQuotients.
Variables (R : realType) (n k : nat).
Local Notation X := (R_n R n.+1).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R n.+1).
Local Notation dotH := (@euclidean_hom_inner_product R n.+1 k).
Local Notation dotY := (@euclidean_inner_product R k).
Local Notation hH := (@euclidean_hom_inner_productP R n.+1 k).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation E := (inner_metric_space hX).
Local Notation YT := (inner_metric_space hY).
Local Notation YN := (real_norm_metric_space GY).
Local Notation HT := (inner_metric_space hH).
Local Notation RT := (real_line_metric R).
Local Notation normal := (@coordinate_head R n).
Local Notation half := [set x : E | 0 < normal x].
Local Notation Leb := (@euclidean_lebesgue_measure R n.+1).
Local Notation mu := (measure_restrict Leb half).
Local Notation hm := (measure_restrict_is_measure (@euclidean_lebesgue_is_measure R n.+1) half).
Local Notation I g a := (is_measure_integral mu (real_total_integrand g) a%:E).
Local Notation Mf T f := (is_measure_measurable_function mu (partial_function_total (f : E -> T))).
Local Notation SqY f := (fun x => (NY (f x))^+2).
Local Notation SqH f := (fun x => (NH (f x))^+2).
Local Notation MY f a := (Mf YT f /\ I (SqY f) a).
Local Notation MH f a := (Mf HT f /\ I (SqH f) a).
Local Notation Lim z := (extended_order_limit (fun j => (z j)%:E) 0).
Local Notation D f := (@current_map_differential R n.+1 k setT f).
Hypotheses (hHalf : measure_measurable Leb half) (hSepY : is_separable_normed_space GY)
  (hSepH : is_separable_normed_space GH).
Variables (eta : X -> R^o) (J : X -> Hom X R^o) (L : R).
Hypotheses (hEta : is_norm_class_one_field NX NS setT eta J)
  (hInf : norm_class_all_orders GX GS half eta)
  (hL : 0 <= L) (hEtaB : forall x, `|eta x| <= 1)
  (hJ : forall x y, `|J x y| <= L*NX y).
Variables (domain K : set E).
Hypotheses (hDomain : forall x, domain x -> norm_domain_interior NX domain x)
  (hK : compact K) (hKD : K `<=` domain)
  (hOff : forall x, ~ K x -> eta x = 0 /\ J x = 0).
Local Notation P := (half `&` domain).
Local Notation e := (@coordinate_basis R n.+1).
Local Notation Q b t f := (difference_quotient_dir f b t).
Variables (A : S_m H R^o 2) (M c : R).
Local Notation rank_one := (@euclidean_rank_one_hom R n.+1 k).
Local Notation alpha := (c/2).
Local Notation op := (symmetric_operator_norm GH.1 (fun z : R^o => `|z|)).
Hypotheses (hM : 0 < M) (hA : (op A <= M%:E)%E) (hc : 0 < c)
  (hRank : forall v w, c*(NX v)^+2*(NY w)^+2 <= elliptic_form_value A (rank_one v w) (rank_one v w)).
Variables (u : X -> Y) (F : X -> H).
Local Notation cut s t := (fun x => eta x*:Q (e (lift ord0 s)) t F x).
Hypothesis hWeak : forall theta, is_elliptic_system_test P theta ->
  I (fun x => elliptic_form_value A (F x) (D theta x)) 0.

Theorem giusti_10_5_homogeneous_principal_quotient_bound (u_j : nat -> X -> Y)
    (a b : R) (a_j b_j : nat -> R) :
  (forall j, is_elliptic_system_test half (u_j j)) -> MY u a -> MH F b ->
  (forall j, MY (fun x => u_j j x-u x) (a_j j)) ->
  (forall j, MH (fun x => D (u_j j) x-F x) (b_j j)) ->
  Lim a_j -> Lim b_j ->
  let C1 := 2*((2*M+1)/alpha+1) in
  exists step, 0 < step /\ forall (s : 'I_n) t, 0 < t -> t < step ->
    Mf HT (cut s t) /\ exists h, I (SqH (cut s t)) h /\ h <= C1*L^+2*b.
Proof.
move=> huj hu hF hUE hFE hLA hLB C1.
have hOp0 : (op (0%R : S_m H R^o 2) <= (0:R)%:E)%E.
  apply: (@symmetric_operator_norm_bound R H R^o NH GH.1 NS 2 _ 0).2=> t _.
  by rewrite sform_zeroE normr0.
have hLip x y (hx : domain x) (hy : domain y) : (op (A-A)%R <= (0*NX (y-x))%:E)%E.
  by rewrite subrr mul0r.
have hOsc x (hx : domain x) : (op (A-A)%R <= alpha%:E)%E.
  rewrite subrr; apply: le_trans hOp0 _.
  by rewrite lee_fin divr_ge0 ?ltW ?ler0n.
have hBorel p q : is_borel_function (fun _ : E => (elliptic_form_value A p q : RT)).
  apply: continuous_borel_function.
  exact: cst_continuous.
pose g (_ : X) : Y := 0.
have hg : MY g 0.
  split; first exact: (@measurable_total_constant R E YT mu hm 0).
  have ez : SqY g = fun _ : X => (0:R) by apply: funext=> x; rewrite /g inner_norm0 expr0n.
  by rewrite ez; exact: real_total_zero_integral hm.
have hEq theta : is_elliptic_system_test P theta ->
    exists s, I (fun x => (@euclidean_inner_product R k (g x) (theta x))) s /\
      I (fun x => elliptic_form_value A (F x) (D theta x)) s.
  move=> hTheta; exists 0; split; last exact: hWeak hTheta.
  have ez : (fun x => @euclidean_inner_product R k (g x) (theta x)) = fun _ : X => (0:R).
    by apply: funext=> x; rewrite /g (bil0l (inner_bilinear hY)).
  by rewrite ez; exact: real_total_zero_integral hm.
have [step [hs hSteps]] := @giusti_10_3_uniform_volume_patch R n k hHalf hSepY hSepH eta J L
  hEta hInf hL hEtaB hJ domain K hDomain hK hKD hOff
  (fun _ => A) u g F M 0 A c hBorel hM (fun _ => hA) hc hA hRank hLip hOsc hEq
  u_j a b 0 a_j b_j (ler0n R 0) huj hu hF hg hUE hFE hLA hLB.
exists step; split=> // s t ht htS.
have h := @hSteps s t ht htS.
by rewrite expr0n ?mulr0 ?addr0 in h.
Qed.
End BoundaryHomogeneousPrincipalQuotients.
