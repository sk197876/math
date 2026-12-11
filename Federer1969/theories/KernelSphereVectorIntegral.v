(** Federer (1969), 5.2.8(1), p. 544: the vector integrals over
    the unit sphere S^(m-1) with respect to H^(m-1) of
    <chi(x - r u) - y, u_i K(u)>, their existence and their bound
    by the supremum of |chi(x - r u) - y| times kappa_0. The
    integrand is a total function which vanishes off the sphere,
    integrated with respect to the Hausdorff measure of degree k
    (Federer's case is k = m-1). *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations TensorUP Bilinear EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness InnerOwnNormTopology EuclideanCoordinateMetric
  RealNormUP NormMetric CompleteMetricUP VectorDaniellHypotheses NormDifferentialUP NormClassOneUP
  NormOpenDomainLaws NormClassZeroTopology NormClassZeroScalarProduct NormClassZeroBilinear
  NormBoundedBilinearUP RealPower HolderPowerCutoff
  HausdorffMeasure HausdorffClosedCoverAgreement BorelRegularMeasureUP TopologicalBorel
  MeasureUP MeasureAlmostBasic MeasureFiniteClosure MeasurableFunctionUP
  PartialFunctionUP PartialFunctionBasic PartialFunctionPreimages MeasurableTotalCutoff
  MeasureIntegralUP MeasureIntegralGraphEquivalence MeasureSubsetIntegral
  SummableRealFunctionUP EuclideanSphereMeasurable
  MeasureVectorIntegralUP ContinuousRealFunctional TotalVectorIntegralDomination
  EssentialHomogeneityUP KernelSphereDilation KernelSphereHomogeneous.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section KernelSphereVectorIntegral.
Variable R : realType.
Variables m k : nat.
Local Notation X := (R_n R m).
Local Notation ip := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm ip).
Local Notation hN := (inner_norm_real_norm ip).
Local Notation T := (real_norm_metric_space hN).
Local Notation H := (@hausdorff_measure R (inner_metric_space ip) k).
Local Notation hH := (@hausdorff_measure_is_measure R (inner_metric_space ip) k).
Local Notation S := ([set u : X | N u = 1]).
Local Notation punctured := (fun w : X => is_true (w != 0)).
Variables U V W : lmodType R.
Variables (NU : U -> R) (NV : V -> R) (NW : W -> R).
Hypotheses (hNU : is_real_norm NU) (hNV : is_real_norm NV)
  (hNW : is_real_norm NW).
Variable B : U -> V -> W.
Hypothesis hB : bilinear B.
Hypothesis hPair : forall u v, NW (B u v) <= NU u * NV v.
Variables (f : X -> U) (K : X -> V).
Local Notation Wm := (real_norm_metric_space hNW).

(** Source for [kernel_sphere_borel_measurable]: Federer 2.10.1,
    p. 171, and 2.3.2, p. 73. The Hausdorff measure on R^m is
    Borel regular, hence every Borel set for the Euclidean norm is
    H^k measurable. *)
Lemma kernel_sphere_borel_measurable (A : set X) :
  @borel_set T A -> measure_measurable H A.
Proof.
move=> hA.
apply: (@borel_regular_borel_measurable R (inner_metric_space ip) H hH
  (@hausdorff_measure_borel_regular R _ k)).
exact: (inner_own_norm_borel_iff ip A).2 hA.
Qed.

(** Source for [kernel_sphere_punctured_measurable]: Federer
    5.2.7, p. 542, with respect to H^k instead of L^m. A field of
    class 0 on the punctured space is H^k measurable, whatever its
    value at the origin. *)
Lemma kernel_sphere_punctured_measurable (g : X -> W) :
  norm_class_zero N NW punctured g ->
  is_measure_measurable_function H
    (partial_function_total (fun w => (g w : Wm))).
Proof.
move=> hg.
pose A : set T := [set w | w != 0].
have hA : @open T A := @norm_class_zero_domain_open R X W N NW hN A g hg.
constructor.
- rewrite partial_function_total_domain; exact: measure_almost_everywhere_true hH.
- move=> O hO.
  rewrite partial_function_total_preimage.
  pose P : set T := [set w | A w /\ O (g w)].
  have hP : @open T P.
    rewrite openE=> w [hw hgw].
    have hNearA : nbhs w A by move: hA; rewrite openE; exact: (fun h => h w hw).
    have hNearO : nbhs (g w : Wm) O.
      by move: hO; rewrite openE; exact: (fun h => h (g w) hgw).
    have hCont := @norm_class_zero_continuous_at R X W N NW hN hNW A g w hg hw.
    have hNear : nbhs w [set v : T | O (g v)] := hCont O hNearO.
    exact: filterI hNearA hNear.
  have hPMeas := kernel_sphere_borel_measurable (open_borel_set hP).
  case: (pselect (O (g 0)))=> hAtZero.
  + have hEq : [set w : T | O (g w)] = P `|` [set (0 : T)].
      apply/seteqP; split=> w.
      * move=> hw; case: (eqVneq w 0)=> hW; [by right | left; exact: conj hW hw].
      * by move=> [[_ hw]| ->].
    change (measure_measurable H [set w : T | O (g w)]).
    rewrite hEq.
    apply: (@measure_measurable_union R X H hH _ _ hPMeas).
    apply: kernel_sphere_borel_measurable.
    apply: closed_borel_set.
    exact: compact_closed (@metric_hausdorff R T) (@compact_set1 T 0).
  + have hEq : [set w : T | O (g w)] = P.
      apply/seteqP; split=> w.
      * move=> hw; split=> //; apply/eqP=> he.
        by move: hw; rewrite he.
      * by move=> [_ hw].
    change (measure_measurable H [set w : T | O (g w)]).
    by rewrite hEq.
Qed.

(** Source for [kernel_sphere_coordinate_class_zero]: Federer
    5.2.8(1), p. 544. The coordinate u_i is of class 0, since
    |h_i| <= |h|. *)
Lemma kernel_sphere_coordinate_class_zero (A : X -> Prop) (i : 'I_m) :
  (forall a, A a -> norm_domain_interior N A a) ->
  norm_class_zero N (fun t : R^o => `|t|) A (fun u : X => (u i : R^o)).
Proof.
move=> hA a ha; split; first exact: hA.
move=> e he; exists e; split=> // h _ hh.
rewrite ffunE addrAC subrr add0r.
exact: le_lt_trans (euclidean_coordinate_norm_bound i h) hh.
Qed.

(** Source for [kernel_sphere_input_class_zero]: Federer
    5.2.8(1), p. 544. Composition of a field of class 0 with the
    affine map [u |-> x - r u], followed by translation by y, is of
    class 0. *)
Lemma kernel_sphere_input_class_zero (A : X -> Prop) (x : X) (y : U) (r : R) :
  (forall a, A a -> norm_domain_interior N A a) ->
  norm_class_zero N NU (fun _ => True) f ->
  norm_class_zero N NU A (fun u => f (x - r *: u) - y).
Proof.
move=> hA hf a ha; split; first exact: hA.
move=> e he.
have [_ hc] := hf (x - r *: a) Logic.I.
have [d [hd hClose]] := hc e he.
have hz : 0 < `|r| + 1 by rewrite ltr_wpDl.
exists (d / (`|r| + 1)); split; first by rewrite divr_gt0.
move=> h _ hh.
have hShift : x - r *: (a + h) = (x - r *: a) + - (r *: h).
  by rewrite scalerDr opprD addrA.
have hDiff : f (x - r *: (a + h)) - y - (f (x - r *: a) - y) =
    f ((x - r *: a) + - (r *: h)) - f (x - r *: a).
  by rewrite hShift opprB addrA subrK.
rewrite hDiff; apply: hClose=> //.
rewrite inner_normN inner_normZ.
have hMul : N h * (`|r| + 1) < d by rewrite -ltr_pdivlMr.
have hLe : `|r| * N h <= N h * (`|r| + 1).
  by rewrite mulrDr mulr1 mulrC lerDl inner_norm_nonnegative.
exact: le_lt_trans hLe hMul.
Qed.

(** Source for [kernel_sphere_holder_class_zero]: Federer 5.2.8,
    p. 542. A Hölder field with positive exponent is of class 0. *)
Lemma kernel_sphere_holder_class_zero (delta beta : R) :
  0 < delta -> 0 <= beta ->
  (forall x y, NU (f x - f y) <= beta * real_power (N (x - y)) delta) ->
  norm_class_zero N NU (fun _ => True) f.
Proof.
move=> hDelta hBeta hHolder a _; split; first exact: norm_full_domain_interior.
move=> e he.
have hC : 0 < beta + 1 by rewrite ltr_wpDl.
have he2 : 0 < e / 2 by rewrite divr_gt0.
have [d [hd hRadius]] := holder_positive_power_cutoff hC hDelta he2.
exists d; split=> // h _ hh.
have hNh : 0 <= N h := inner_norm_nonnegative ip h.
have hPow := hRadius (N h) hNh (ltW hh).
have hP := real_power_nonnegative (N h) delta.
have hBound := hHolder (a + h) a.
have hSub : a + h - a = h by rewrite addrAC subrr add0r.
rewrite hSub in hBound.
have hb1 : beta <= beta + 1 by rewrite lerDl.
have hMono := ler_wpM2r hP hb1.
apply: le_lt_trans hBound _.
apply: le_lt_trans (le_trans hMono hPow) _.
by rewrite ltr_pdivrMr ?ltr0n // ltr_pMr // ltr1n.
Qed.
(** Source for [kernel_sphere_vector_integral]: Federer 5.2.8(1),
    p. 544. The unit-sphere integral of <chi(x - r u) - y, u_i K(u)>
    exists, its norm is at most M kappa_0 whenever M bounds
    |chi(x - r u) - y| on the sphere, and its values under the
    continuous linear functionals are the scalar sphere integrals.
    The vector integrand is the total function which vanishes off
    the sphere; the measure is H^k on R^m. *)
Theorem kernel_sphere_vector_integral (x : X) (y : U) (r M kappa : R) (i : 'I_m) :
  norm_class_zero N NU (fun _ => True) f ->
  norm_class_zero N NV punctured K ->
  (forall u : X, N u = 1 -> NU (f (x - r *: u) - y) <= M) ->
  is_measure_subset_integral H S (real_total_integrand (fun u => NV (K u))) kappa%:E ->
  is_separable_normed_space hNW -> is_complete_metric_space Wm ->
  exists z : W,
    is_measure_vector_integral H (partial_function_total (fun u : X =>
      ((if pselect (S u) then u i *: B (f (x - r *: u) - y) (K u) else 0) : Wm))) z /\
    NW z <= M * kappa /\
    forall a : {linear W -> R^o}, is_continuous_real_functional hNW a ->
      is_measure_subset_integral H S
        (real_total_integrand (fun u : X => u i * a (B (f (x - r *: u) - y) (K u))))
        (a z)%:E.
Proof.
move=> hf hK hM hKappa hSep hComplete.
have hInt a : punctured a -> norm_domain_interior N punctured a.
  by move=> ha; exact: (hK a ha).1.
have hIn := kernel_sphere_input_class_zero x y r hInt hf.
have hCo := kernel_sphere_coordinate_class_zero i hInt.
have hScK := norm_class_zero_scalar_product hNV hCo hK.
have hBnd : norm_bounded_bilinear NU NV NW B.
  split; first exact hB.
  exists 1; split; first exact ler01.
  by move=> u v; rewrite mul1r.
have hG := norm_class_zero_bilinear hNU hNV hNW hBnd hIn hScK.
have hGEq : (fun u : X => B (f (x - r *: u) - y) ((u i : R^o) *: K u)) =
    (fun u : X => u i *: B (f (x - r *: u) - y) (K u)).
  by apply: funext=> u; rewrite (bilZr hB).
rewrite hGEq in hG.
have hMeas := kernel_sphere_punctured_measurable hG.
have hS1 := @euclidean_norm_sphere_hausdorff_measurable R m k 1.
have hCut := @measurable_total_cutoff R _ Wm H hH S
  (fun u : X => (u i *: B (f (x - r *: u) - y) (K u) : Wm)) 0 hS1 hMeas.
have hDom : is_measure_integral H
    (real_total_integrand (fun u : X => if pselect (S u) then M * NV (K u) else 0))
    (M * kappa)%:E.
  apply/kernel_sphere_subset_cut_iff.
  exact: (@kernel_sphere_subset_scale R _ H hH S (fun u => NV (K u)) kappa M hKappa).
have hBound (u : X) :
    NW (if pselect (S u) then u i *: B (f (x - r *: u) - y) (K u) else 0) <=
    (if pselect (S u) then M * NV (K u) else 0).
  case: (pselect (S u))=> hu /=.
  - rewrite (real_seminorm_scale hNW.1).
    have hu1 : N u = 1 := hu.
    have hui : `|u i| <= 1 by rewrite -hu1; exact: euclidean_coordinate_norm_bound.
    have hBw := hPair (f (x - r *: u) - y) (K u).
    have hNV0 := real_seminorm_nonnegative hNV.1 (K u).
    have hMu := ler_wpM2r hNV0 (hM u hu1).
    have hNW0 := real_seminorm_nonnegative hNW.1 (B (f (x - r *: u) - y) (K u)).
    apply: le_trans (ler_wpM2r hNW0 hui) _.
    rewrite mul1r; exact: le_trans hBw hMu.
  - by rewrite (real_seminorm_zero hNW.1).
have [z [hz hzB]] := @dominated_total_vector_integral_exists R _ W NW hNW hComplete
  H hH _ _ (M * kappa) hSep hCut hDom hBound.
exists z; split; first exact hz.
split; first exact hzB.
move=> a ha.
have hI := hz.2 a ha.
apply/kernel_sphere_subset_cut_iff.
apply: (measure_integral_graph_equivalent _ hI)=> u t.
rewrite real_total_integrand_graph.
split.
- move=> [v [hv <-]]; rewrite -hv.
  by case: (pselect (S u))=> hu /=; [rewrite [a (_ *: _)]linearZ | rewrite linear0].
- move=> <-.
  exists (if pselect (S u) then u i *: B (f (x - r *: u) - y) (K u) else 0).
  split=> //.
  by case: (pselect (S u))=> hu /=; [rewrite [a (_ *: _)]linearZ | rewrite linear0].
Qed.

(** Source for [kernel_sphere_vector_integral_bounded]: Federer
    5.2.8(1), p. 544, with the bound |chi| <= mu of 5.2.8: the
    supremum of |chi(x - r u) - y| is at most mu + |y|. *)
Corollary kernel_sphere_vector_integral_bounded (x : X) (y : U) (r M kappa : R)
    (i : 'I_m) :
  norm_class_zero N NU (fun _ => True) f ->
  norm_class_zero N NV punctured K ->
  (forall w, NU (f w) <= M) ->
  is_measure_subset_integral H S (real_total_integrand (fun u => NV (K u))) kappa%:E ->
  is_separable_normed_space hNW -> is_complete_metric_space Wm ->
  exists z : W,
    is_measure_vector_integral H (partial_function_total (fun u : X =>
      ((if pselect (S u) then u i *: B (f (x - r *: u) - y) (K u) else 0) : Wm))) z /\
    NW z <= (M + NU y) * kappa /\
    forall a : {linear W -> R^o}, is_continuous_real_functional hNW a ->
      is_measure_subset_integral H S
        (real_total_integrand (fun u : X => u i * a (B (f (x - r *: u) - y) (K u))))
        (a z)%:E.
Proof.
move=> hf hK hM hKappa hSep hComplete.
have hBound (u : X) : N u = 1 -> NU (f (x - r *: u) - y) <= M + NU y.
  move=> _.
  have hTri := real_seminorm_triangle hNU.1 (f (x - r *: u)) (- y).
  rewrite (real_seminorm_negate hNU.1) in hTri.
  apply: le_trans hTri _.
  by rewrite lerD2r.
exact: (kernel_sphere_vector_integral i hf hK hBound hKappa hSep hComplete).
Qed.
(** Source for [kernel_sphere_term]: Federer 5.2.8(1), p. 544,
    the sphere terms of the first display. For a positively
    homogeneous kernel of degree lambda, the scalar integral over the
    sphere of radius r arising from the annular Gauss-Green identity
    equals r^(k+lambda) times every continuous linear functional of
    the vector integral over the unit sphere. *)
Theorem kernel_sphere_term (lambda : R) (x : X) (y : U) (r M kappa : R)
    (i : 'I_m) :
  0 < r -> kernel_positively_homogeneous lambda K ->
  norm_class_zero N NU (fun _ => True) f ->
  norm_class_zero N NV punctured K ->
  (forall u : X, N u = 1 -> NU (f (x - r *: u) - y) <= M) ->
  is_measure_subset_integral H S (real_total_integrand (fun u => NV (K u))) kappa%:E ->
  is_separable_normed_space hNW -> is_complete_metric_space Wm ->
  exists z : W,
    is_measure_vector_integral H (partial_function_total (fun u : X =>
      ((if pselect (S u) then u i *: B (f (x - r *: u) - y) (K u) else 0) : Wm))) z /\
    NW z <= M * kappa /\
    forall a : {linear W -> R^o}, is_continuous_real_functional hNW a ->
      is_measure_subset_integral H [set w : X | N w = r]
        (real_total_integrand (fun w : X =>
          (N w)^-1 * w i * a (B (f (x - w) - y) (K w))))
        (real_power r (k%:R + lambda) * a z)%:E.
Proof.
move=> hr hHom hf hK hM hKappa hSep hComplete.
have [z [hz [hzB hScalar]]] :=
  kernel_sphere_vector_integral i hf hK hM hKappa hSep hComplete.
exists z; split; first exact hz.
split; first exact hzB.
move=> a ha.
exact: ((@kernel_sphere_homogeneous_transfer R m k U V W B hB f K lambda x y i a r
  (a z) hr hHom).1 (hScalar a ha)).
Qed.
End KernelSphereVectorIntegral.
