(** Federer (1969), 5.2.9, p. 545: if -1 < lambda,
      phi(s) = |s|^lambda (alpha + beta log|s|)     for s <> 0,
    and T is a map of class infinity of R^m - {0} into a Banach space,
    then there is a map K of class infinity on R^m - {0} with
      K(x) = int_{S^(m-1)} phi(x . u) T(u) dH^(m-1) u.
    Near b <> 0 one rotates by the local orthogonal frames R(x) of
    3.2.47 and obtains
      K(x) = |x|^lambda [ int phi(w_j) T(<w, R(x)>) dH^(m-1) w
               + log|x| int psi(w_j) T(<w, R(x)>) dH^(m-1) w ],
    with psi(s) = beta |s|^lambda; both integrals are of class
    infinity by differentiation under the integral sign. *)
From HB Require Import structures.
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology normedtype lra.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct InnerProductUP InnerNorm InnerMetric
  HilbertFormCompactness EuclideanCoordinateMetric EuclideanCoordinateTopology
  OrthogonalMaps EuclideanRectangularAdjoint EuclideanOrthogonalAdjointInverse
  NormClassOneUP NormRegularity NormRegularityOperations
  NormRegularityLinearMaps NormRegularityBilinear NormRegularityFiniteSum
  NormClassHigherDerivative EuclideanBlockCoordinates EuclideanBlockLinearMaps
  CompleteMetricUP VectorDaniellHypotheses HausdorffMeasure MeasureUP
  MeasurableFunctionUP MeasureAlmostUP MeasureAlmostBasic MeasureAlmostEquality
  PartialFunctionUP PartialFunctionBasic SummableRealFunctionUP
  MeasureVectorIntegralUP MeasureVectorIntegralAlmostEquality
  TotalVectorIntegralArithmetic RealPower RealExponentialSealed
  EssentialKernelHigherDilation SphereIntegralOpenClass
  SphereIntegralRadialSmooth SphereIntegralLocalFrame SphereIntegralRotation
  SphereIntegralWeight SphereIntegralProfile SphereIntegralBlock
  SphereIntegralParametric.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SphereKernelIntegral.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation ip := (@euclidean_inner_productP R m).
Local Notation dot := (@euclidean_inner_product R m).
Local Notation N := (inner_norm ip).
Local Notation hN := (inner_norm_real_norm ip).
Local Notation M := (inner_metric_space ip).
Local Notation H := (@hausdorff_measure R M (m - 1)).
Local Notation hH := (@hausdorff_measure_is_measure R M (m - 1)).
Local Notation S := ([set u : X | N u = 1]).
Local Notation punctured := (fun x : X => is_true (x != 0)).
Variable V : lmodType R.
Variable NV : V -> R.
Hypothesis hNV : is_real_norm NV.
Local Notation Vm := (real_norm_metric_space hNV).

(** Source for [sphere_kernel_integrand]: the integrand
    u |-> phi(x . u) T(u) on S^(m-1) of Federer 5.2.9, p. 545,
    extended by 0 off S^(m-1). *)
Definition sphere_kernel_integrand (phi : R -> R) (T : X -> V) (x u : X) : V :=
  if pselect (S u) then phi (dot x u) *: T u else 0.

(** Source for [sphere_kernel]: the value
    K(x) = int_{S^(m-1)} phi(x . u) T(u) dH^(m-1) u of Federer 5.2.9,
    p. 545, where the integral exists (2.4.12, p. 87), and 0
    elsewhere. *)
Definition sphere_kernel (phi : R -> R) (T : X -> V) (x : X) : V :=
  if pselect (exists v, is_measure_vector_integral H
    (partial_function_total (fun u => (sphere_kernel_integrand phi T x u : Vm)))
    v) is left e then projT1 (cid e) else 0.

(** Source for [sphere_kernelE]: uniqueness of the integral,
    Federer 2.4.12, p. 87. *)
Lemma sphere_kernelE (phi : R -> R) (T : X -> V) (x : X) (v : V) :
  is_measure_vector_integral H
    (partial_function_total (fun u => (sphere_kernel_integrand phi T x u : Vm)))
    v -> sphere_kernel phi T x = v.
Proof.
move=> hv; rewrite /sphere_kernel; case: pselect=> [e|ne]; last first.
  by case: ne; exists v.
exact: (measure_vector_integral_unique (projT2 (cid e)) hv).
Qed.

(** Source for [sphere_vector_integral_rotation_inverse]: Federer
    5.2.9, p. 545, invariance of H^(m-1) under an orthogonal map g,
    read from the rotated integral back to the original one. *)
Lemma sphere_vector_integral_rotation_inverse (g : Hom X X) (f : X -> V)
    (y : V) :
  is_orthogonal_map dot dot (hom_as_linear g) ->
  is_measure_vector_integral H (partial_function_total (fun w : X =>
    ((if pselect (S w) then f (g w) else 0) : Vm))) y ->
  is_measure_vector_integral H (partial_function_total (fun u : X =>
    ((if pselect (S u) then f u else 0) : Vm))) y.
Proof.
move=> hg hI.
pose gs := euclidean_rectangular_adjoint g.
have hgs : is_orthogonal_map dot dot (hom_as_linear gs).
  exact: euclidean_orthogonal_adjoint_orthogonal.
have hc : cancel gs g := euclidean_orthogonal_adjoint_cancel_reverse hg.
have hR := sphere_vector_integral_rotation (f := fun w => f (g w)) hgs hI.
have hEq : (fun w : X => if pselect (S w) then f (g (gs w)) else 0) =
    (fun w : X => if pselect (S w) then f w else 0).
  by apply: funext=> w; rewrite hc.
by rewrite -hEq.
Qed.
End SphereKernelIntegral.

Section SphereKernelLocal.
Variable R : realType.
Variable n : nat.
Local Notation m := n.+1.
Local Notation X := (R_n R m).
Local Notation Z := (R_n R (m + m)).
Local Notation ip := (@euclidean_inner_productP R m).
Local Notation dot := (@euclidean_inner_product R m).
Local Notation N := (inner_norm ip).
Local Notation hN := (inner_norm_real_norm ip).
Local Notation NZ := (inner_norm (@euclidean_inner_productP R (m + m))).
Local Notation hNZ :=
  (inner_norm_real_norm (@euclidean_inner_productP R (m + m))).
Local Notation M := (inner_metric_space ip).
Local Notation H := (@hausdorff_measure R M (m - 1)).
Local Notation hH := (@hausdorff_measure_is_measure R M (m - 1)).
Local Notation S := ([set u : X | N u = 1]).
Local Notation punctured := (fun x : X => is_true (x != 0)).
Local Notation eps := (@coordinate_basis R m).
Local Notation NR := (fun t : R^o => `|t|).
Local Notation hNR := (scalar_absolute_value_norm R).
Local Notation log := (@RealExponential.logarithm R).
Variable V : lmodType R.
Variable NV : V -> R.
Hypothesis hNV : is_real_norm NV.
Local Notation Vm := (real_norm_metric_space hNV).
Hypothesis hVs : is_separable_normed_space hNV.
Hypothesis hVc : is_complete_metric_space Vm.
Variables lambda alpha beta : R.
Hypothesis hlambda : -1 < lambda.
Variable phi : R -> R.
Hypothesis hphi :
  forall s, s != 0 -> phi s = kernel_profile lambda alpha beta s.
Variable T : X -> V.
Hypothesis hT : norm_class_all_orders hN hNV punctured T.

(** Source for [frame_sum_eval]: <w, L> = sum_i w_i <e_i, L> for a
    linear map L of R^m, Federer 1.1.1. *)
Lemma frame_sum_eval (L : Hom X X) (w : X) :
  \sum_i w i *: L (eps i) = L w.
Proof.
rewrite -{2}(euclidean_coordinate_expansion w) -hom_as_linearE linear_sum.
by apply: eq_bigr=> i _; rewrite linearZ hom_as_linearE.
Qed.

(** Source for [frame_integrand]: the map
    (y, w) |-> T(<w, R(y)>) of Federer 5.2.9, p. 545, written through
    the columns <e_i, R(y)> of R(y). *)
Definition frame_integrand (Rf : X -> Hom X X) (z : Z) : V :=
  T (\sum_i (block_last z) i *: Rf (block_first z) (eps i)).

(** Source for [frame_integrandE]: Federer 5.2.9, p. 545. *)
Lemma frame_integrandE (Rf : X -> Hom X X) (y w : X) :
  frame_integrand Rf (block_pair y w) = T (Rf y w).
Proof.
by rewrite /frame_integrand block_pair_first block_pair_last frame_sum_eval.
Qed.

(** Source for [frame_integrand_smooth]: Federer 5.2.9, p. 545. If
    the columns of R are of class infinity on an open set U and R(y)
    is orthogonal for y in U, then (y, w) |-> T(<w, R(y)>) is of class
    infinity on the set of pairs with y in U and w <> 0. *)
Lemma frame_integrand_smooth (U : X -> Prop) (Rf : X -> Hom X X) :
  (forall y, U y -> norm_domain_interior N U y) ->
  (forall i, norm_class_all_orders hN hN U (fun y => Rf y (eps i))) ->
  (forall y, U y -> is_orthogonal_map dot dot (hom_as_linear (Rf y))) ->
  norm_class_all_orders hNZ hNV (@block_domain R m m U) (frame_integrand Rf).
Proof.
move=> hU hCol hOrth k.
pose O := @block_domain R m m U.
have hO : forall z, O z -> norm_domain_interior NZ O z.
  exact: (@block_domain_interior R m m U hU).
have hFirstB : norm_bounded_linear NZ N (@euclidean_first_block_map R m m).
  exists 1; split; first exact: ler01.
  move=> z; rewrite mul1r.
  change (N (block_first z) <= NZ z).
  by rewrite -{2}(block_pair_split z); exact: block_pair_first_norm.
have hFirst : norm_class hNZ hN O (@block_first R m m) k.
  have h := @norm_class_linear R Z X NZ N hNZ hN O
    (@euclidean_first_block_map R m m) k hO hFirstB.
  exact: (norm_class_domain_agreement (fun _ _ => erefl) h).
have hColZ i : norm_class hNZ hN O
    (fun z => Rf (block_first z) (eps i)) k.
  apply: (@norm_class_compose_on R Z X X NZ N N hNZ hN hN O U _ _ k _ hFirst
    (hCol i k)).
  by move=> z [hz _].
have hCoord i : norm_class hNZ hNR O (fun z : Z => ((block_last z) i : R^o)) k.
  pose L := hom_of_linear
    (@sphere_coordinate_functional R (m + m) (rshift m i)).
  have hLB : norm_bounded_linear NZ NR L.
    exists 1; split; first exact: ler01.
    move=> z; rewrite mul1r hom_of_linearE.
    exact: euclidean_coordinate_norm_bound.
  have h := @norm_class_linear R Z R^o NZ NR hNZ hNR O L k hO hLB.
  apply: (norm_class_domain_agreement _ h)=> z _.
  by rewrite hom_of_linearE /block_last /= ffunE.
have hSum : norm_class hNZ hN O
    (fun z => \sum_i (block_last z) i *: Rf (block_first z) (eps i)) k.
  apply: (@norm_class_finite_sum R Z X NZ N hNZ hN O 'I_m
    (fun i z => (block_last z) i *: Rf (block_first z) (eps i)) k hO)=> i.
  exact: (norm_class_scalar_product (hCoord i) (hColZ i)).
apply: (@norm_class_compose_on R Z X V NZ N NV hNZ hN hNV O punctured _ T k
  _ hSum (hT k)).
move=> z [hz hw]; rewrite frame_sum_eval.
rewrite -(inner_norm_gt0 ip) (orthogonal_norm_preserved _ (hOrth _ hz)).
by rewrite inner_norm_gt0.
Qed.

(** Source for [kernel_weight_hypotheses]: Federer 5.2.9, p. 545.
    The weights w |-> phi(w_j) and w |-> psi(w_j) on S^(m-1) are
    H^(m-1) measurable and absolutely summable, since lambda > -1. *)
Lemma kernel_weight_hypotheses (j : 'I_m) :
  is_measure_measurable_function H (partial_function_total
    (sphere_coordinate_weight j (kernel_profile lambda alpha beta)
      : X -> real_line_metric R)) /\
  summable_real_functions H (fun w =>
    `|sphere_coordinate_weight j (kernel_profile lambda alpha beta) w|) /\
  is_measure_measurable_function H (partial_function_total
    (sphere_coordinate_weight j (fun s => beta * real_power `|s| lambda)
      : X -> real_line_metric R)) /\
  summable_real_functions H (fun w =>
    `|sphere_coordinate_weight j (fun s => beta * real_power `|s| lambda) w|).
Proof.
have hzA := kernel_profile_class_zero lambda alpha beta.
have hzB := kernel_profile_logarithm_class_zero lambda beta.
have hl := hlambda.
pose e := (lambda + 1) / 2.
have he : 0 < e by rewrite /e; lra.
have hb : 0 <= `|beta| / e by rewrite divr_ge0 // ltW.
have ht2 : -1 < lambda - e by rewrite /e; lra.
have ht3 : -1 < lambda + e by rewrite /e; lra.
split; first exact: sphere_coordinate_weight_measurable hzA.
split.
  apply: (sphere_coordinate_weight_summable j hzA (normr_ge0 alpha) hb hb
    hlambda ht2 ht3)=> s hs.
  exact: kernel_profile_bound.
split; first exact: sphere_coordinate_weight_measurable hzB.
apply: (sphere_coordinate_weight_summable j hzB (normr_ge0 beta) (lexx 0)
  (lexx 0) hlambda hlambda hlambda)=> s hs.
rewrite !mul0r !addr0 normrM (ger0_norm (real_power_nonnegative _ _)).
exact: lexx.
Qed.

(** Source for [sphere_kernel_local]: Federer 5.2.9, p. 545. Every
    b <> 0 has an open neighbourhood B in R^m - {0} and a map G of
    class infinity on B with
      G(x) = int_{S^(m-1)} phi(x . u) T(u) dH^(m-1) u     for x in B,
    namely
      G(x) = |x|^lambda [ int phi(w_j) T(<w, R(x)>) dH^(m-1) w
               + log|x| int psi(w_j) T(<w, R(x)>) dH^(m-1) w ]. *)
Lemma sphere_kernel_local (b : X) : b != 0 ->
  exists B : X -> Prop, B b /\ (forall x, B x -> x != 0) /\
    (forall x, B x -> norm_domain_interior N B x) /\
    exists G : X -> V, norm_class_all_orders hN hNV B G /\
      forall x, B x -> is_measure_vector_integral H
        (partial_function_total (fun u =>
          (sphere_kernel_integrand phi T x u : Vm))) (G x).
Proof.
move=> hb.
have [j [U [Rf [hUb [hU0 [hUi [_ [hCol [hOrth [_ hDot]]]]]]]]]] :=
  sphere_local_frame hb.
have hPsi := frame_integrand_smooth hUi hCol hOrth.
have [hAM [hAS [hBM hBS]]] := kernel_weight_hypotheses j.
pose hA := sphere_coordinate_weight j (kernel_profile lambda alpha beta).
pose hB := sphere_coordinate_weight j (fun s => beta * real_power `|s| lambda).
have hAOff : forall w, ~ S w -> hA w = 0.
  by move=> w hw; rewrite /hA /sphere_coordinate_weight; case: pselect.
have hBOff : forall w, ~ S w -> hB w = 0.
  by move=> w hw; rewrite /hB /sphere_coordinate_weight; case: pselect.
have [hFA hIA] := @parametric_integral_smooth R m m (m - 1) V NV hNV hVs hVc
  hA hAM hAS hAOff U hUi _ hPsi.
have [hFB hIB] := @parametric_integral_smooth R m m (m - 1) V NV hNV hVs hVc
  hB hBM hBS hBOff U hUi _ hPsi.
pose FA := @parametric_integral R m m (m - 1) V NV hNV hA (frame_integrand Rf).
pose FB := @parametric_integral R m m (m - 1) V NV hNV hB (frame_integrand Rf).
pose G x := real_power (N x) lambda *: (FA x + log (N x) *: FB x).
have hUP : forall x, U x -> punctured x by [].
exists U; split=> //; split=> //; split=> //.
exists G; split.
  move=> k.
  have hP := @norm_class_open_restriction R X R^o N NR hN hNR punctured U _ k
    hU0 hUi (radial_power_norm_class ip lambda k).
  have hL := @norm_class_open_restriction R X R^o N NR hN hNR punctured U _ k
    hU0 hUi (radial_logarithm_norm_class ip k).
  exact: (norm_class_scalar_product hP (norm_class_add (hFA k)
    (norm_class_scalar_product hL (hFB k)))).
move=> x hx.
have hx0 := hU0 x hx.
have hNx : 0 < N x by rewrite inner_norm_gt0.
apply: (sphere_vector_integral_rotation_inverse (hOrth x hx)).
have hSB := @total_vector_integral_scale R _ V NV hNV H hH _ _ (log (N x))
  (hIB x hx).
have hAdd := @total_vector_integral_add R _ V NV hNV H hH _ _ _ _ (hIA x hx)
  hSB.
have hS := @total_vector_integral_scale R _ V NV hNV H hH _ _
  (real_power (N x) lambda) hAdd.
apply: (@measure_vector_integral_almost_equal R _ V NV hNV H hH _ _ _ hS).
apply/measure_almost_equal_total.
apply: (@measure_null_subset R _ H hH _ _ _ (sphere_coordinate_zero_null R j)).
move=> w /= hne.
have hw : S w.
  apply: contrapT=> hw; apply: hne.
  rewrite (hAOff w hw) (hBOff w hw) !scale0r scaler0 addr0 scaler0.
  by case: pselect.
split=> //; apply: contrapT=> hwj; apply: hne.
have hwj' : w j != 0 by apply/eqP.
rewrite /hA /hB /sphere_coordinate_weight.
case: pselect=> [hSw|hSw]; last by [].
rewrite (negbTE hwj') !frame_integrandE (hDot x w hx) hphi; last first.
  by rewrite mulf_neq0 // gt_eqF.
rewrite (kernel_profile_dilation _ _ _ hNx hwj').
by rewrite scalerA -scalerDl scalerA.
Qed.

(** Source for [sphere_kernel_smooth_succ]: Federer 5.2.9, p. 545,
    for m >= 1. *)
Theorem sphere_kernel_smooth_succ :
  norm_class_all_orders hN hNV punctured (sphere_kernel hNV phi T) /\
  forall x, x != 0 -> is_measure_vector_integral H
    (partial_function_total (fun u =>
      (sphere_kernel_integrand phi T x u : Vm))) (sphere_kernel hNV phi T x).
Proof.
split.
  move=> k.
  apply: (@open_class_local R m V NV hNV k punctured (sphere_kernel hNV phi T)).
    move=> x hx; exact: (essential_kernel_punctured_interior hN).
  move=> b hb.
  have [B [hBb [hB0 [hBi [G [hG hI]]]]]] := sphere_kernel_local hb.
  exists B; split=> //; split=> //.
  apply: (norm_class_domain_agreement _ (hG k))=> x hx.
  by rewrite (sphere_kernelE (hI x hx)).
move=> x hx.
have [B [hBx [_ [_ [G [_ hI]]]]]] := sphere_kernel_local hx.
by rewrite (sphere_kernelE (hI x hBx)); exact: hI.
Qed.
End SphereKernelLocal.

(** Source for [euclidean_zero_dimension_trivial]: R^0 = {0}. *)
Lemma euclidean_zero_dimension_trivial (R : realType) (a : R_n R 0) : a = 0.
Proof. by apply/ffunP=> [[]]. Qed.

Section Federer529.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation ip := (@euclidean_inner_productP R m).
Local Notation dot := (@euclidean_inner_product R m).
Local Notation N := (inner_norm ip).
Local Notation hN := (inner_norm_real_norm ip).
Local Notation H := (@hausdorff_measure R (inner_metric_space ip) (m - 1)).
Local Notation punctured := (fun x : X => is_true (x != 0)).
Local Notation log := (@RealExponential.logarithm R).
Variable V : lmodType R.
Variable NV : V -> R.
Hypothesis hNV : is_real_norm NV.
Local Notation Vm := (real_norm_metric_space hNV).

(** Source for [federer_5_2_9]: Federer 5.2.9, p. 545. If
    -1 < lambda, phi(s) = |s|^lambda (alpha + beta log|s|) for s <> 0,
    and T is of class infinity on R^m - {0} with values in the Banach
    space V, then there is a map K of class infinity on R^m - {0} with
      K(x) = int_{S^(m-1)} phi(x . u) T(u) dH^(m-1) u
    for x <> 0. The integral is the Banach-valued integral of 2.4.12,
    p. 87; V is assumed separable. *)
Theorem federer_5_2_9 (lambda alpha beta : R) (phi : R -> R) (T : X -> V) :
  is_separable_normed_space hNV -> is_complete_metric_space Vm ->
  -1 < lambda ->
  (forall s, s != 0 ->
    phi s = real_power `|s| lambda * (alpha + beta * log `|s|)) ->
  norm_class_all_orders hN hNV punctured T ->
  exists K : X -> V, norm_class_all_orders hN hNV punctured K /\
    forall x, x != 0 -> is_measure_vector_integral H
      (partial_function_total (fun u =>
        ((if pselect (N u = 1) then phi (dot x u) *: T u else 0) : Vm)))
      (K x).
Proof.
move=> hVs hVc hlambda hphi hT.
case: m T hT=> [|n] T hT.
  exists (fun _ => 0); split.
    move=> k; apply: (@open_class_local R 0 V NV hNV k).
      by move=> a; rewrite (euclidean_zero_dimension_trivial a) eqxx.
    by move=> b; rewrite (euclidean_zero_dimension_trivial b) eqxx.
  by move=> x; rewrite (euclidean_zero_dimension_trivial x) eqxx.
have [hK hI] := @sphere_kernel_smooth_succ R n V NV hNV hVs hVc lambda alpha
  beta hlambda phi hphi T hT.
by exists (sphere_kernel hNV phi T); split.
Qed.
End Federer529.
