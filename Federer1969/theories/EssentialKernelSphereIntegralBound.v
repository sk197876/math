(** Federer (1969), 5.2.7, p. 542: retain the two original
    sphere-integral coefficients in the estimate for the kernel. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerNorm
  InnerMetric HilbertFormCompactness RealNormUP RealPower RealExponentialSealed
  HausdorffMeasure MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP
  MeasureSubsetIntegral MeasureIntegralComparison PartialFunctionUP PartialExtendedOrderLoci
  RealSubsetIntegralGraph SummableRealFunctionUP SummableRealArithmetic ExtendedRealOrderTopology
  EssentialHomogeneityUP EssentialKernelRadialBounds.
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
Local Notation N := (inner_norm ip).
Local Notation hN := (inner_norm_real_norm ip).
Local Notation T := (inner_metric_space ip).
Local Notation H := (@hausdorff_measure R T (m-1)).
Local Notation hH := (@hausdorff_measure_is_measure R T (m-1)).
Local Notation S := ([set x:X|N x = 1]).
Variable V : lmodType R.
Variable NV : V -> R.
Hypothesis hNV : is_real_norm NV.
Variable degree : R.
Variables K P Q : X->V.

(** Source for [essential_kernel_sphere_integral_bound]: Federer
    5.2.7, p. 542, the displayed polar estimate, before multiplying
    by the radial Jacobian. The coefficients beta and gamma are the
    actual Hausdorff integrals of the two profiles on the unit sphere. *)
Theorem essential_kernel_sphere_integral_bound (r beta gamma z:R) :
  0<r -> kernel_logarithmic_polynomial degree P -> kernel_positively_homogeneous degree Q ->
  (forall x, x!=0 -> K x=RealExponential.logarithm (N x)*:P x+Q x) ->
  is_measure_subset_integral H S (real_total_integrand (fun x=>NV (P x))) beta%:E ->
  is_measure_subset_integral H S (real_total_integrand (fun x=>NV (Q x))) gamma%:E ->
  is_measure_subset_integral H S (real_total_integrand (fun x=>NV (K (r*:x)))) z%:E ->
  z<=real_power r degree*(`|RealExponential.logarithm r|*beta+gamma).
Proof.
move=>hr hP hQ hK hb hc hz.
pose U x := if pselect (S x) then NV (P x) else 0.
pose V0 x := if pselect (S x) then NV (Q x) else 0.
pose F x := if pselect (S x) then NV (K (r*:x)) else 0.
have hOn (G:X->R) x : S x -> (if pselect (S x) then G x else 0)=G x.
  move=>hx; by case: (pselect (S x))=>// hNo; contradiction.
have hOff (G:X->R) x : ~S x -> (if pselect (S x) then G x else 0)=0.
  move=>hx; by case: (pselect (S x))=>// hYes; contradiction.
have hU := (@real_subset_integral_total R X H S (fun x=>NV (P x)) U beta%:E
  (hOn _) (hOff _)).1 hb.
have hV := (@real_subset_integral_total R X H S (fun x=>NV (Q x)) V0 gamma%:E
  (hOn _) (hOff _)).1 hc.
have hF := (@real_subset_integral_total R X H S (fun x=>NV (K (r*:x))) F z%:E
  (hOn _) (hOff _)).1 hz.
pose L := `|RealExponential.logarithm r|.
pose a := real_power r degree.
pose G x := a*(L*U x+V0 x).
have hScaled := @real_total_integral_scale R X H hH U beta L hU.
have hSum := real_total_integral_add hH hScaled hV.
have hG := @real_total_integral_scale R X H hH _ _ a hSum.
have hDom : measure_almost_everywhere H (partial_extended_le_locus (real_total_integrand F) (real_total_integrand G)).
  apply: (@measure_almost_everywhere_mono R X H hH setT _ _ (measure_almost_everywhere_true hH))=>x _.
  exists (F x)%:E,(G x)%:E.
  split; first by apply/real_total_integrand_graph.
  split; first by apply/real_total_integrand_graph.
  rewrite lee_fin /F /G /U /V0.
  case: (pselect (S x))=>hx.
  - exact: (@essential_kernel_norm_dilated_bound R X V N NV hN hNV degree K P Q
      hP hQ hK r x hr hx).
  - by rewrite mulr0 addr0 mulr0.
have hLe := @measure_integral_monotone R X H hH _ _ _ _ hF hG hDom.
by rewrite lee_fin in hLe.
Qed.
End SphereKernelIntegral.
