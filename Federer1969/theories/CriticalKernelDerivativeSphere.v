(** Federer (1969), 5.2.8(5), p. 543, with the proof on p. 544: the
    sphere term
    Z_r(x) = int_{S^(m-1)} <chi(x - r u) - chi(x), u_i K(u)> dH^(m-1) u
    satisfies |Z_r(x)| <= beta r^delta kappa_0, and
    |Z_r(x+h) - Z_r(x)| <= 2 beta |h|^delta kappa_0. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom TensorUP Bilinear GrassmannAbbreviations
  EuclideanInnerProduct InnerNorm InnerMetric HilbertFormCompactness FiniteCoordinates
  RealNormUP NormMetric CompleteMetricUP VectorDaniellHypotheses NormClassOneUP
  RealPower MeasureUP MeasurableFunctionUP MeasureIntegralUP MeasureSubsetIntegral
  SummableRealFunctionUP HausdorffMeasure PartialFunctionBasic
  MeasureVectorIntegralUP TotalVectorIntegralArithmetic
  KernelSphereVectorIntegral.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [critical_sphere_rearrange]: Federer 5.2.8(5), p. 544,
    the algebra of the difference of two sphere integrands:
    (a - c) - (d - e) = (a - d) - (c - e). *)
Lemma critical_sphere_rearrange (R : realType) (Y : lmodType R) (a c d e : Y) :
  (a - c) - (d - e) = (a - d) - (c - e).
Proof.
by rewrite !opprB addrACA [RHS]addrACA [(- d) + _]addrC.
Qed.

Section CriticalKernelDerivativeSphere.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation ip := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm ip).
Local Notation hN := (inner_norm_real_norm ip).
Local Notation S := ([set u : X | N u = 1]).
Local Notation punctured := (fun w : X => is_true (w != 0)).
Local Notation H := (@hausdorff_measure R (inner_metric_space ip) (m-1)).
Local Notation hH := (@hausdorff_measure_is_measure R (inner_metric_space ip) (m-1)).
Variables U V W : lmodType R.
Variables (NU : U -> R) (NV : V -> R) (NW : W -> R).
Hypotheses (hNU : is_real_norm NU) (hNV : is_real_norm NV)
  (hNW : is_real_norm NW).
Variable B : U -> V -> W.
Hypothesis hB : bilinear B.
Hypothesis hPair : forall u v, NW (B u v) <= NU u * NV v.
Variables (f : X -> U) (K : X -> V).
Local Notation WT := (real_norm_metric_space hNW).

(** Source for [critical_sphere_term]: Federer 5.2.8(5), p. 543, with
    the proof on p. 544 ("Taking y = chi(x)"): for r > 0 the integral
    Z_r(x) = int_{S^(m-1)} <chi(x - r u) - chi(x), u_i K(u)> dH^(m-1) u
    exists and |Z_r(x)| <= beta r^delta kappa_0, because
    |chi(x - r u) - chi(x)| <= beta r^delta for u in S^(m-1). *)
Lemma critical_sphere_term (i : 'I_m) (x : X) (r delta beta kappa0 : R) :
  0 < r -> 0 < delta -> 0 <= beta ->
  (forall z z', NU (f z - f z') <= beta * real_power (N (z - z')) delta) ->
  norm_class_zero N NV punctured K ->
  is_measure_subset_integral H S (real_total_integrand (fun u => NV (K u))) kappa0%:E ->
  is_separable_normed_space hNW -> is_complete_metric_space WT ->
  exists z : W,
    is_measure_vector_integral H (partial_function_total (fun u : X =>
      ((if pselect (S u) then u i *: B (f (x - r *: u) - f x) (K u) else 0 : W)
        : WT))) z /\
    NW z <= beta * real_power r delta * kappa0.
Proof.
move=> hr hd hBeta hHolder hK hk0 hSW hCW.
have hf0 := kernel_sphere_holder_class_zero hd hBeta hHolder.
have hMb (u : X) : N u = 1 -> NU (f (x - r *: u) - f x) <=
    beta * real_power r delta.
  move=> hu; have hH := hHolder (x - r *: u) x.
  rewrite addrAC subrr add0r inner_normN inner_normZ hu mulr1 in hH.
  by rewrite (gtr0_norm hr) in hH.
have [z [hz [hzB _]]] := kernel_sphere_vector_integral hNU hNV hB hPair i hf0 hK
  hMb hk0 hSW hCW.
by exists z.
Qed.

(** Source for [critical_sphere_term_holder]: Federer 5.2.8(5),
    p. 543, the Hölder estimate of the sphere term in the proof on
    p. 544: if Z(x) is the integral
    int_{S^(m-1)} <chi(x - rho u) - chi(x), u_i K(u)> dH^(m-1) u
    for every x, then |Z(x+h) - Z(x)| <= 2 beta |h|^delta kappa_0,
    since the difference of the integrands at x+h and x is
    <[chi(x+h - rho u) - chi(x - rho u)] - [chi(x+h) - chi(x)], u_i K(u)>. *)
Lemma critical_sphere_term_holder (i : 'I_m) (Z : X -> W) (rho delta beta kappa0 : R) :
  0 < delta -> 0 <= beta ->
  (forall z z', NU (f z - f z') <= beta * real_power (N (z - z')) delta) ->
  norm_class_zero N NV punctured K ->
  is_measure_subset_integral H S (real_total_integrand (fun u => NV (K u))) kappa0%:E ->
  is_separable_normed_space hNW -> is_complete_metric_space WT ->
  (forall x, is_measure_vector_integral H (partial_function_total (fun u : X =>
      ((if pselect (S u) then u i *: B (f (x - rho *: u) - f x) (K u) else 0 : W)
        : WT))) (Z x)) ->
  forall x h, NW (Z (x + h) - Z x) <=
    2 * beta * real_power (N h) delta * kappa0.
Proof.
move=> hd hBeta hHolder hK hk0 hSW hCW hZ x h.
pose f2 := fun z => f (z + h) - f z.
have hShift z : N ((z + h) - z) = N h by rewrite addrAC subrr add0r.
have hHolder2 z z' : NU (f2 z - f2 z') <=
    (2 * beta) * real_power (N (z - z')) delta.
  rewrite /f2 critical_sphere_rearrange.
  apply: le_trans (real_seminorm_triangle hNU.1 _ _) _.
  rewrite (real_seminorm_negate hNU.1).
  have h1 := hHolder (z + h) (z' + h).
  have h2 := hHolder z z'.
  have hzz : (z + h) - (z' + h) = z - z'.
    by rewrite opprD addrACA subrr addr0.
  rewrite hzz in h1.
  lra.
have hB2 : 0 <= 2 * beta by rewrite mulr_ge0 // ler0n.
have hf2 := kernel_sphere_holder_class_zero hd hB2 hHolder2.
have hMb (u : X) : N u = 1 -> NU (f2 (x - rho *: u) - f2 x) <=
    2 * beta * real_power (N h) delta.
  move=> _; rewrite /f2.
  apply: le_trans (real_seminorm_triangle hNU.1 _ _) _.
  rewrite (real_seminorm_negate hNU.1).
  have h1 := hHolder (x - rho *: u + h) (x - rho *: u).
  have h2 := hHolder (x + h) x.
  rewrite hShift in h1; rewrite hShift in h2.
  lra.
have [z [hz [hzB _]]] := @kernel_sphere_vector_integral R m (m-1) U V W NU NV NW
  hNU hNV hNW B hB hPair f2 K x (f2 x) rho _ kappa0 i hf2 hK hMb hk0 hSW hCW.
have hD := total_vector_integral_subtract hH (hZ (x + h)) (hZ x).
have hEq : (fun u : X =>
    (if pselect (S u) then u i *: B (f (x + h - rho *: u) - f (x + h)) (K u)
      else 0 : W) -
    (if pselect (S u) then u i *: B (f (x - rho *: u) - f x) (K u) else 0)) =
  (fun u : X =>
    if pselect (S u) then u i *: B (f2 (x - rho *: u) - f2 x) (K u) else 0).
  apply: funext=> u; case: (pselect (S u))=> hu; last by rewrite subrr.
  rewrite -scalerBr -(bilBl hB) /f2 critical_sphere_rearrange.
  by rewrite [x + h - _]addrAC.
rewrite hEq in hD.
have hzE := measure_vector_integral_unique hD hz.
by rewrite hzE.
Qed.
End CriticalKernelDerivativeSphere.
