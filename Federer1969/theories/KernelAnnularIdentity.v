(** Federer (1969), 5.2.8(1), p. 544: the vector form of the
    annular integration by parts for a smooth input and a kernel
    of class infinity on the punctured space. The sphere integrals
    are taken over the spheres of radius eps and rho themselves. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions classical_sets
  reals constructive_ereal topology lra.
From Federer Require Import Hom TensorUP Bilinear RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws NormClassOneUP NormRegularity NormRegularityOperations
  NormRegularityLinearMaps NormRegularityBilinear NormBoundedBilinearUP
  NormDifferentialBilinearProduct NormBilinearDifferentialAlgebra
  NormDifferentialFiniteCalculus NormDifferentialLinear NormDifferentialSubtraction
  ProductInnerDifferential NormPartialDerivative EssentialKernelHigherDilation
  LinearGroupTopology InnerNorm InnerMetric HilbertFormCompactness
  GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct
  MetricClosedBalls EuclideanLebesgueDimensions HausdorffMeasure
  PartialFunctionBasic MeasureIntegralUP MeasureSubsetIntegral MeasureVectorIntegralUP
  ContinuousRealFunctional ContinuousRealFunctionalBound
  WeakDerivativeFieldVectorIntegral SummableRealFunctionUP SummableRealArithmetic
  RealSubsetIntegralGraph MeasureIntegralGraphEquivalence MeasureIntegralUniqueness
  ScalarAnnularBoundary.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [kernel_annular_functional_integral]: the defining
    dual evaluation of the vector integral in Federer 2.4.12, p. 87,
    applied to a total integrand in the proof of 5.2.8(1), p. 544. *)
Lemma kernel_annular_functional_integral (R : realType) (Z : choiceType)
    (Y : lmodType R) (NY : Y -> R) (hNY : is_real_norm NY)
    (mu : set Z -> \bar R) (v : Z -> Y) (z : Y) (a : {linear Y -> R^o}) :
  is_measure_vector_integral mu
    (partial_function_total (fun w => (v w : real_norm_metric_space hNY))) z ->
  is_continuous_real_functional hNY a ->
  is_measure_integral mu (real_total_integrand (fun w => a (v w))) (a z)%:E.
Proof.
move=> hI ha.
apply: (measure_integral_graph_equivalent _ (hI.2 a ha))=> w t.
by rewrite total_functional_evaluation_graph real_total_integrand_graph.
Qed.

Section KernelAnnularIdentity.
Variable R : realType.
Variables U V W : lmodType R.
Variables (NU : U -> R) (NV : V -> R) (NW : W -> R).
Hypotheses (hNU : is_real_norm NU) (hNV : is_real_norm NV)
  (hNW : is_real_norm NW).
Variable B : U -> V -> W.
Hypothesis hB : bilinear B.
Hypothesis hPair : forall u v, NW (B u v) <= NU u * NV v.

Section Successor.
Variable k : nat.
Local Notation n := k.+1.
Local Notation X := (R_n R n).
Local Notation ip := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm ip).
Local Notation hN := (inner_norm_real_norm ip).
Local Notation T := (real_norm_metric_space hN).
Local Notation ball := (fun r => @metric_closed_ball R T 0 r).
Local Notation sphere := (fun r => [set w : X | N w = r]).
Local Notation mu := (@euclidean_lebesgue_measure R n).
Local Notation H := (@hausdorff_measure R (inner_metric_space ip) k).
Local Notation NS := (fun t : R^o => `|t|).
Local Notation hNS := (@scalar_absolute_value_norm R).
Local Notation E i := (@coordinate_basis R n i).
Local Notation WT := (real_norm_metric_space hNW).

(** Source for [kernel_annular_identity_successor]: the vector
    identity of Federer 5.2.8(1), p. 544, before the change to the
    unit sphere. The derivative of θ(w) = ⟨χ(x−w)−y, K(w)⟩ is
    −⟨D_iχ(x−w), K(w)⟩ + ⟨χ(x−w)−y, D_iK(w)⟩, and the annular
    Gauss–Green identity gives the outer minus the inner sphere term.
    The dimension is written as a successor. *)
Theorem kernel_annular_identity_successor (i : 'I_n)
    (f fi : X -> U) (K Ki : X -> V) (x : X) (y : U) (e rho : R)
    (Q A Se Srho : W) :
  0 < e -> e < rho ->
  norm_class_all_orders hN hNU (fun _ => True) f ->
  (forall z, has_norm_partial_derivative NU f z i (fi z)) ->
  norm_class_all_orders hN hNV (fun w => w != 0) K ->
  (forall w, w != 0 -> has_norm_partial_derivative NV K w i (Ki w)) ->
  is_measure_vector_integral mu (partial_function_total (fun w =>
    (B (fi (x-w)) (if pselect ((ball rho `\` ball e) w) then K w else 0) : WT))) Q ->
  is_measure_vector_integral mu (partial_function_total (fun w =>
    (B (f (x-w) - y) (if pselect ((ball rho `\` ball e) w) then Ki w else 0) : WT))) A ->
  is_measure_vector_integral H (partial_function_total (fun w =>
    (B (f (x-w) - y)
      (if pselect (sphere e w) then ((N w)^-1 * w i) *: K w else 0) : WT))) Se ->
  is_measure_vector_integral H (partial_function_total (fun w =>
    (B (f (x-w) - y)
      (if pselect (sphere rho w) then ((N w)^-1 * w i) *: K w else 0) : WT))) Srho ->
  Q = A - Srho + Se.
Proof.
move=> he heR hf hfi hK hKi hQ hA hSe hSrho.
have h2 : (1+1:R) != 0 by rewrite lt0r_neq0 // addr_gt0 // ltr01.
have [Df hDf] := (norm_class_firstP hN hNU (fun _ => True) f).1 (hf 1%N).
have [DK hDK] := (norm_class_firstP hN hNV (fun w => w != 0) K).1 (hK 1%N).
have hId : norm_bounded_linear N N (@hom_identity R X).
  by exists 1; split; [exact: ler01 | move=> h; rewrite hom_identityE mul1r].
have hPair1 u v : NW (B u v) <= 1 * (NU u * NV v) by rewrite mul1r; exact: hPair.
have hBB : norm_bounded_bilinear NU NV NW B.
  by split=> //; exists 1; split; [exact: ler01 | exact: hPair1].
have hInt w : w != 0 -> norm_domain_interior N (fun w : X => w != 0) w.
  by move=> hw; exact: (essential_kernel_punctured_interior hN hw).
apply: (@continuous_real_functionals_separate R W NW hNW)=> a ha.
have [C [hC hBound]] := continuous_real_functional_bound ha.
pose alpha : Hom W R^o := hom_of_linear a.
have hAlpha : norm_bounded_linear NW NS alpha.
  by exists C; split; [exact: ltW hC | move=> v; rewrite hom_of_linearE; exact: hBound].
pose phi (w : X) : R^o := alpha (B (f (x-w) - y) (K w)).
have hClass : norm_class_all_orders hN hNS (fun w => w != 0) phi.
  move=> j.
  have hc := norm_class_constant hN hN x j hInt.
  have hl := norm_class_linear hN hN j hInt hId.
  have hp : norm_class hN hN (fun w : X => w != 0) (fun w => x - w) j.
    exact: (norm_class_subtract hc hl).
  have hfx : norm_class hN hNU (fun w : X => w != 0) (fun w => f (x - w)) j.
    exact: (@norm_class_compose_on R X X U N N NU hN hN hNU
      (fun w : X => w != 0) (fun _ => True) (fun w => x - w) f j (fun _ _ => I) hp (hf j)).
  have hg : norm_class hN hNU (fun w : X => w != 0) (fun w => f (x - w) - y) j.
    exact: (norm_class_subtract hfx (norm_class_constant hN hNU y j hInt)).
  have ht := norm_class_bilinear hNW hBB hg (hK j).
  exact: (norm_class_postcompose_linear hNS hAlpha ht).
pose L (w : X) : Hom X U :=
  hom_comp (Df (x-w)) (0 - @hom_identity R X) - 0.
pose D (w : X) : Hom X R^o :=
  hom_comp alpha (norm_bilinear_product_linear_term hB (f (x-w) - y) (K w) (L w) (DK w)).
have hD w : w != 0 -> has_norm_differential N NS (fun w => w != 0) phi w (D w).
  move=> hw.
  have hI := hInt w hw.
  have hp : has_norm_differential N N (fun w : X => w != 0) (fun w => x - w) w
      (0 - @hom_identity R X).
    exact: (norm_differential_subtract hN hN
      (norm_differential_constant hN hN x hI) (norm_differential_linear hN hN hI hId)).
  have hfx : has_norm_differential N NU (fun w : X => w != 0) (fun w => f (x - w)) w
      (hom_comp (Df (x-w)) (0 - @hom_identity R X)).
    have hDfx := norm_class_one_differential hDf (a := x - w) I.
    exact: (norm_differential_compose_on hN hN hNU (B := fun _ : X => True)
      (fun _ _ => I) hp hDfx).
  have hg : has_norm_differential N NU (fun w : X => w != 0) (fun w => f (x - w) - y) w (L w).
    exact: (norm_differential_subtract hN hNU hfx (norm_differential_constant hN hNU y hI)).
  have ht := norm_differential_bilinear_product hN hNU hNV hNW hB ler01 hPair1 hg
    (norm_class_one_differential hDK hw).
  exact: (norm_differential_postcompose hN ht hAlpha).
have [a0 [b0 [hShell [hInner hOuter]]]] :=
  scalar_punctured_annular_derivative_integral h2 i he heR hClass hD.
have hDfi w : Df (x-w) (E i) = fi (x-w).
  exact: (norm_partial_derivative_unique hNU
    (norm_differential_partial hN hNU (norm_class_one_differential hDf (a := x - w) I) i)
    (hfi (x-w))).
have hDKi w : w != 0 -> DK w (E i) = Ki w.
  move=> hw; exact: (norm_partial_derivative_unique hNV
    (norm_differential_partial hN hNV (norm_class_one_differential hDK hw) i) (hKi w hw)).
have hNeg v : (0 - @hom_identity R X) v = - v.
  change ((0 : Hom X X) v - @hom_identity R X v = - v).
  by rewrite hom_zeroE hom_identityE sub0r.
have hBN u v : B (- u) v = - B u v.
  by rewrite -scaleN1r (bilZl hB) scaleN1r.
have hProd (u : U) (v : V) (L1 : Hom X U) (M1 : Hom X V) h :
    norm_bilinear_product_linear_term hB u v L1 M1 h = B (L1 h) v + B u (M1 h).
  by [].
have hSubE (F G : Hom X U) v : (F - G) v = F v - G v.
  exact: (linB (hom_eval_linear v) F G).
have hDvalue w : w != 0 ->
    D w (E i) = a (B (f (x-w) - y) (Ki w)) - a (B (fi (x-w)) (K w)).
  move=> hw.
  rewrite /D hom_compE /alpha hom_of_linearE hProd /L hSubE hom_zeroE subr0 hom_compE.
  have hDfiN : Df (x-w) (- E i) = - fi (x-w).
    by rewrite -hDfi; exact: linearN.
  rewrite hNeg hDfiN (hDKi w hw) hBN linearD linearN.
  exact: addrC.
have hm := euclidean_lebesgue_is_measure R n.
have hBall r w : ball r w <-> N w <= r.
  change (N (0-w) <= r <-> N w <= r).
  by rewrite sub0r (real_seminorm_negate hN.1).
have hQa := kernel_annular_functional_integral hQ ha.
have hAa := kernel_annular_functional_integral hA ha.
have hDiff := real_total_integral_subtract hm hAa hQa.
have hShellT : is_measure_integral mu (real_total_integrand (fun w =>
    a (B (f (x-w) - y) (if pselect ((ball rho `\` ball e) w) then Ki w else 0)) -
    a (B (fi (x-w)) (if pselect ((ball rho `\` ball e) w) then K w else 0))))
    (b0 - a0)%:E.
  apply: (proj1 (real_subset_integral_total mu _ _ _) hShell)=> w hw.
  - case: (pselect ((ball rho `\` ball e) w))=> [hw'|hw']; last by contradiction.
    have hw0 : w != 0.
      apply/eqP=> h0; apply: hw.2; apply/(hBall e w).
      by rewrite h0 (real_seminorm_zero hN.1); exact: ltW.
    by rewrite (hDvalue w hw0).
  - case: (pselect ((ball rho `\` ball e) w))=> [hw'|hw']; first by contradiction.
    by rewrite !(bil0r hB) !linear0 addr0.
have e1 := measure_integral_unique hShellT hDiff.
case: e1=> e1.
have hSphere r (Sr : W) (c : R) :
    is_measure_vector_integral H (partial_function_total (fun w =>
      (B (f (x-w) - y)
        (if pselect (sphere r w) then ((N w)^-1 * w i) *: K w else 0) : WT))) Sr ->
    is_measure_subset_integral H (sphere r)
      (real_total_integrand (fun w => (N w)^-1 * w i * phi w)) c%:E ->
    c = a Sr.
  move=> hS hc.
  have hSa := kernel_annular_functional_integral hS ha.
  have hcT : is_measure_integral H (real_total_integrand (fun w =>
      a (B (f (x-w) - y)
        (if pselect (sphere r w) then ((N w)^-1 * w i) *: K w else 0)))) c%:E.
    apply: (proj1 (real_subset_integral_total H _ _ _) hc)=> w hw.
    - case: (pselect (sphere r w))=> [hw'|hw']; last by contradiction.
      by rewrite (bilZr hB) linearZ /phi /alpha hom_of_linearE.
    - case: (pselect (sphere r w))=> [hw'|hw']; first by contradiction.
      by rewrite (bil0r hB) linear0.
  have hEq := measure_integral_unique hcT hSa.
  by case: hEq.
have e2 := hSphere e Se a0 hSe hInner.
have e3 := hSphere rho Srho b0 hSrho hOuter.
rewrite linearD linearB -e2 -e3.
move: e1; move: (a A) (a Q)=> p q h.
have h' : (b0 - a0 : R) = p - q := h.
clear h; lra.
Qed.
End Successor.

Section General.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation ip := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm ip).
Local Notation hN := (inner_norm_real_norm ip).
Local Notation T := (real_norm_metric_space hN).
Local Notation ball := (fun r => @metric_closed_ball R T 0 r).
Local Notation sphere := (fun r => [set w : X | N w = r]).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation H := (@hausdorff_measure R (inner_metric_space ip) (m-1)).
Local Notation WT := (real_norm_metric_space hNW).

(** Source for [kernel_annular_identity]: Federer 5.2.8(1),
    p. 544, the vector identity before the change to the unit
    sphere, in every positive dimension m. The Hausdorff measure
    of dimension m−1 is used on the spheres of radius eps and rho.
    The kernel is restricted to the annulus and to the spheres. *)
Theorem kernel_annular_identity (i : 'I_m)
    (f fi : X -> U) (K Ki : X -> V) (x : X) (y : U) (e rho : R)
    (Q A Se Srho : W) :
  (0 < m)%N -> 0 < e -> e < rho ->
  norm_class_all_orders hN hNU (fun _ => True) f ->
  (forall z, has_norm_partial_derivative NU f z i (fi z)) ->
  norm_class_all_orders hN hNV (fun w => w != 0) K ->
  (forall w, w != 0 -> has_norm_partial_derivative NV K w i (Ki w)) ->
  is_measure_vector_integral mu (partial_function_total (fun w =>
    (B (fi (x-w)) (if pselect ((ball rho `\` ball e) w) then K w else 0) : WT))) Q ->
  is_measure_vector_integral mu (partial_function_total (fun w =>
    (B (f (x-w) - y) (if pselect ((ball rho `\` ball e) w) then Ki w else 0) : WT))) A ->
  is_measure_vector_integral H (partial_function_total (fun w =>
    (B (f (x-w) - y)
      (if pselect (sphere e w) then ((N w)^-1 * w i) *: K w else 0) : WT))) Se ->
  is_measure_vector_integral H (partial_function_total (fun w =>
    (B (f (x-w) - y)
      (if pselect (sphere rho w) then ((N w)^-1 * w i) *: K w else 0) : WT))) Srho ->
  Q = A - Srho + Se.
Proof.
case: m i f fi K Ki x=> [|k] i f fi K Ki x; first by [].
move=> _ he heR hf hfi hK hKi hQ hA hSe hSrho.
rewrite subSS subn0 in hSe.
rewrite subSS subn0 in hSrho.
exact: (@kernel_annular_identity_successor k i f fi K Ki x y e rho Q A Se Srho
  he heR hf hfi hK hKi hQ hA hSe hSrho).
Qed.

(** Source for [kernel_annular_identity_cut_integrands]: the same
    identity of Federer 5.2.8(1), p. 544, with the integrands
    themselves restricted. The inner and outer sphere integrands are
    u_i θ, where θ(w) = ⟨χ(x−w)−y, K(w)⟩ and u = w/|w|. *)
Theorem kernel_annular_identity_cut_integrands (i : 'I_m)
    (f fi : X -> U) (K Ki : X -> V) (x : X) (y : U) (e rho : R)
    (Q A Se Srho : W) :
  (0 < m)%N -> 0 < e -> e < rho ->
  norm_class_all_orders hN hNU (fun _ => True) f ->
  (forall z, has_norm_partial_derivative NU f z i (fi z)) ->
  norm_class_all_orders hN hNV (fun w => w != 0) K ->
  (forall w, w != 0 -> has_norm_partial_derivative NV K w i (Ki w)) ->
  is_measure_vector_integral mu (partial_function_total (fun w =>
    ((if pselect ((ball rho `\` ball e) w) then B (fi (x-w)) (K w) else 0 : W) : WT))) Q ->
  is_measure_vector_integral mu (partial_function_total (fun w =>
    ((if pselect ((ball rho `\` ball e) w) then B (f (x-w) - y) (Ki w) else 0 : W) : WT))) A ->
  is_measure_vector_integral H (partial_function_total (fun w =>
    ((if pselect (sphere e w) then ((N w)^-1 * w i) *: B (f (x-w) - y) (K w) else 0
      : W) : WT))) Se ->
  is_measure_vector_integral H (partial_function_total (fun w =>
    ((if pselect (sphere rho w) then ((N w)^-1 * w i) *: B (f (x-w) - y) (K w) else 0
      : W) : WT))) Srho ->
  Q = A - Srho + Se.
Proof.
move=> hm he heR hf hfi hK hKi hQ hA hSe hSrho.
have hCut (P : set X) (g : X -> U) (h : X -> V) :
    (fun w => (B (g w) (if pselect (P w) then h w else 0) : WT)) =
    (fun w => ((if pselect (P w) then B (g w) (h w) else 0 : W) : WT)).
  apply: funext=> w; case: (pselect (P w))=> hw; first by [].
  exact: (bil0r hB).
have hScaled (P : set X) (g : X -> U) (c : X -> R) (h : X -> V) :
    (fun w => (B (g w) (if pselect (P w) then c w *: h w else 0) : WT)) =
    (fun w => ((if pselect (P w) then c w *: B (g w) (h w) else 0 : W) : WT)).
  apply: funext=> w; case: (pselect (P w))=> hw.
  - exact: (bilZr hB).
  - exact: (bil0r hB).
have hT (Z : choiceType) (nu : set Z -> \bar R) (F G : Z -> WT) (z : W) :
    F = G -> is_measure_vector_integral nu (partial_function_total F) z ->
    is_measure_vector_integral nu (partial_function_total G) z.
  by move=> ->.
apply: (kernel_annular_identity hm he heR hf hfi hK hKi).
- exact: (hT _ _ _ _ _ (esym (hCut _ (fun w => fi (x-w)) K)) hQ).
- exact: (hT _ _ _ _ _ (esym (hCut _ (fun w => f (x-w) - y) Ki)) hA).
- exact: (hT _ _ _ _ _
    (esym (hScaled _ (fun w => f (x-w) - y) (fun w => (N w)^-1 * w i) K)) hSe).
- exact: (hT _ _ _ _ _
    (esym (hScaled _ (fun w => f (x-w) - y) (fun w => (N w)^-1 * w i) K)) hSrho).
Qed.
End General.
End KernelAnnularIdentity.
