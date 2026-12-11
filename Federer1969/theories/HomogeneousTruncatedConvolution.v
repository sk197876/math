(** Federer (1969), 5.2.8(2), p. 543. When the degree exceeds
    minus the dimension, the integrals on annuli converge to
    the integral over the ball, with the printed two bounds. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology lra.
From Federer Require Import GrassmannAbbreviations TensorUP EuclideanInnerProduct
  Hom FiniteCoordinates FiniteNormMetricPolish HomSpaceTopology HomSpaceNormTopology
  InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormMetric
  CompleteMetricUP VectorDaniellHypotheses NormClassOneUP RealPower EuclideanLebesgueDimensions
  EuclideanDistributionMeasureContext MetricClosedBalls TopologicalBorel
  MeasureUP MeasureAlmostBasic MeasureFiniteClosure HausdorffMeasure
  MeasurableFunctionUP MeasureSubsetIntegral PartialFunctionBasic PartialFunctionPreimages
  SummableRealFunctionUP LocallyIntegrableVectorFieldUP HolderPowerCutoff
  EssentialHomogeneityUP EssentialKernelConvolutionUP EssentialKernelLocalIntegral
  EssentialKernelMeasurability HomogeneousKernelBallBound BoundedKernelIntegral
  KernelAnnularConvergence EssentialKernelOperatorConvolution.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section HomogeneousTruncatedConvolution.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation ip := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm ip).
Local Notation hN := (inner_norm_real_norm ip).
Local Notation T := (real_norm_metric_space hN).
Local Notation ball := (fun r => @metric_closed_ball R T 0 r).
Local Notation H := (@hausdorff_measure R (inner_metric_space ip) (m-1)).
Local Notation S := ([set x : X | N x = 1]).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation hm := (euclidean_lebesgue_is_measure R m).
Variables U V W : lmodType R.
Variables (NU : U -> R) (NV : V -> R) (NW : W -> R).
Hypotheses (hNU : is_real_norm NU) (hNV : is_real_norm NV)
  (hNW : is_real_norm NW).
Variable B : U -> V -> W.
Hypothesis hB : bilinear B.
Hypothesis hPair : forall u v, NW (B u v) <= NU u * NV v.
Variables (f : X -> U) (K : X -> V).
Local Notation Y := (real_norm_metric_space hNU).
Local Notation cut A := (fun w => if pselect (A w) then K w else 0).

(** Source for [kernel_holder_input_measurable]: Federer 5.2.8,
    p. 542. The original positive Hölder exponent makes the bounded
    input continuous and hence Lebesgue measurable. *)
Local Lemma kernel_holder_input_measurable delta beta :
  0 < delta -> 0 <= beta ->
  (forall x y, NU (f x - f y) <= beta * real_power (N (x-y)) delta) ->
  is_measure_measurable_function mu
    (partial_function_total (fun x => (f x : Y))).
Proof.
move=> hDelta hBeta hHolder.
have hCont : continuous (fun x : T => (f x : Y)).
  move=> x O hO.
  have [eta hEta hInside] := proj1
    (metricType_numDomainType.nbhs_mdistP (f x : Y) O) hO.
  have hBudget : 0 < eta/2 by rewrite divr_gt0 // ltr0n.
  have hC : 0 < beta+1 by lra.
  have [d [hd hRadius]] :=
    @holder_positive_power_cutoff R (beta+1) delta (eta/2) hC hDelta hBudget.
  apply: (proj2 (metricType_numDomainType.nbhs_mdistP x _)).
  exists d=> // y hNear; apply: hInside.
  change (is_true (N (x-y) < d)) in hNear.
  change (is_true (NU (f x - f y) < eta)).
  have hPow := hRadius (N (x-y))
    (real_seminorm_nonnegative hN.1 _) (ltW hNear).
  have hBeta1 : beta <= beta+1 by lra.
  have hScale := ler_wpM2r (real_power_nonnegative (N (x-y)) delta) hBeta1.
  apply: le_lt_trans (le_trans (hHolder x y) (le_trans hScale hPow)) _.
  lra.
constructor.
- rewrite partial_function_total_domain; exact: measure_almost_everywhere_true hm.
- move=> O hO; rewrite partial_function_total_preimage.
  apply: (@euclidean_distribution_measure_borel R m).
  apply: open_borel_set.
  apply: open_comp hO=> x _; exact: hCont x.
Qed.

(** Source for [homogeneous_truncated_kernel_convolution]: Federer
    5.2.8(2), p. 543. The sphere norm integral gives the coefficient
    of both estimates. The input may be bounded on the entire source,
    since it is the kernel that is restricted to the ball. *)
Theorem homogeneous_truncated_kernel_convolution degree rho delta M beta :
  (0 < m)%N -> 0 < m%:R+degree -> 0 < rho -> 0 < delta < 1 ->
  norm_class_zero N NV (fun x : X => is_true (x != 0)) K ->
  kernel_positively_homogeneous degree K ->
  0 <= M -> (forall x, NU (f x) <= M) ->
  0 <= beta ->
  (forall x y, NU (f x - f y) <= beta * real_power (N (x-y)) delta) ->
  is_separable_normed_space hNU -> is_separable_normed_space hNV ->
  is_separable_normed_space hNW ->
  is_complete_metric_space (real_norm_metric_space hNW) ->
  exists gamma : R, exists g : X -> W, exists ge : R -> X -> W,
    is_measure_subset_integral H S
      (real_total_integrand (fun x => NV (K x))) gamma%:E /\
    is_bilinear_kernel_convolution hNW B f (cut (ball rho)) g /\
    (forall e, 0 <= e <= rho ->
      is_bilinear_kernel_convolution hNW B f
        (cut (ball rho `\` ball e)) (ge e)) /\
    (forall x, NW (g x) <=
      M * (gamma * (real_power rho (m%:R+degree) / (m%:R+degree)))) /\
    (forall x y, NW (g x - g y) <=
      (beta * (gamma * (real_power rho (m%:R+degree) / (m%:R+degree)))) *
        real_power (N (x-y)) delta) /\
    (forall tolerance, 0 < tolerance ->
      exists d, 0 < d /\ d <= rho /\
        forall e, 0 < e <= d -> forall x, NW (ge e x - g x) < tolerance).
Proof.
move=> hDim hDegree hRho /andP [hDelta _] hK hHom hM hInput hBeta hHolder.
move=> hSU hSV hSW hComplete.
have hMeasF := kernel_holder_input_measurable hDelta hBeta hHolder.
have hMeasK := @essential_kernel_measurable R m V NV hNV K hK.
have [gamma [a [hGamma [ha hValue]]]] :=
  @homogeneous_kernel_ball_norm_bound R m V NV hNV K degree rho
    hDim hDegree hRho hK hHom.
pose F x := if pselect (ball rho x) then NV (K x) else 0.
have hBalls r := @euclidean_distribution_measure_borel R m (ball r)
  (closed_borel_set (@metric_closed_ball_closed R T 0 r)).
have hCutNorm (A : set X) (hSub : A `<=` ball rho) w :
    NV (cut A w) <= F w.
  rewrite /F; case: (pselect (A w))=> hw.
  - have hBall := hSub w hw.
    case: (pselect (ball rho w))=> hin; first exact: lexx.
    by contradiction.
  - rewrite (real_seminorm_zero hNV.1).
    case: (pselect (ball rho w))=> hin.
    + exact: real_seminorm_nonnegative hNV.1 _.
    + exact: lexx.
have hDomain (A : set X) (hA : measure_measurable mu A)
    (hSub : A `<=` ball rho) :
    exists q, is_bilinear_kernel_convolution hNW B f (cut A) q /\
      forall x, NW (q x) <= M*a.
  exact: (@bounded_kernel_convolution_exists R m U V W NU NV NW hNU hNV hNW
    B hB hPair f K A F a M (hCutNorm A hSub) ha hM hInput
    hA hMeasF hMeasK hSU hSV hSW hComplete).
have [g [hg hgBound]] := hDomain (ball rho) (hBalls rho) (fun _ h=>h).
have hAnnulus (e : R) :
    exists q, is_bilinear_kernel_convolution hNW B f (cut (ball rho `\` ball e)) q.
  have [q [hq _]] := hDomain (ball rho `\` ball e)
    (@measure_measurable_difference R X mu hm _ _ (hBalls rho) (hBalls e))
    (fun _ h=>h.1).
  by exists q.
have [ge hGe] := choice hAnnulus.
have hLocal : @is_locally_integrable_vector_field R X V N NV hN hNV mu K.
  apply: (@essential_kernel_compact_norm_integral R m V NV hNV degree K
    hDim hDegree hK).
  exists (fun _=>0), K; split; first by left.
  split; first exact hHom.
  by move=>x _; rewrite scaler0 add0r.
exists gamma, g, ge.
split; first exact hGamma.
split; first exact hg.
split; first by move=>e _; exact: hGe e.
split.
- move=>x; exact: le_trans (hgBound x) (ler_wpM2l hM hValue).
split.
- have hExact := hCutNorm (ball rho) (fun _ h=>h).
  move=>x y.
  have h := @bounded_kernel_convolution_holder R m U V W NU NV NW hNV hNW
    B hB hPair f K (ball rho) F a hExact ha g delta beta hBeta hHolder hg x y.
  pose u := real_power (N (x-y)) delta.
  pose c := gamma * (real_power rho (m%:R+degree) / (m%:R+degree)).
  have hc : 0 <= beta*u := mulr_ge0 hBeta (real_power_nonnegative _ _).
  have hScaled : (beta*u)*a <= (beta*u)*c := ler_wpM2l hc hValue.
  have hResult : NW (g x - g y) <= (beta*u)*c := le_trans h hScaled.
  have hOrder : (beta*u)*c = (beta*c)*u by rewrite mulrAC.
  by rewrite hOrder in hResult.
- exact: (@kernel_annular_convergence R m U V W NU NV NW hNU hNV hNW
    B f K rho M g ge hDim hRho hB hPair hM hInput hLocal hg
    (fun e _ => hGe e)).
Qed.
End HomogeneousTruncatedConvolution.

Section HomogeneousOperatorConvolution.
Variable R : realType.
Variables m q : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R q).
Local Notation N := (inner_norm (@euclidean_inner_productP R m)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation T := (real_norm_metric_space hN).
Local Notation ball := (fun r => @metric_closed_ball R T 0 r).
Local Notation NY := (inner_norm (@euclidean_inner_productP R q)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R q)).
Local Notation Z := (Hom Y Y).
Local Notation NZ := (hom_operator_norm (@euclidean_inner_productP R q)
  (@euclidean_inner_productP R q) (@coordinate_basisP R q)).
Local Notation hNZ := (hom_operator_norm_real_norm (@euclidean_inner_productP R q)
  (@euclidean_inner_productP R q) (@coordinate_basisP R q)).
Local Notation H := (@hausdorff_measure R
  (inner_metric_space (@euclidean_inner_productP R m)) (m-1)).
Local Notation S := ([set x : X | N x = 1]).
Local Notation apply_operator := (fun (u : Y) (z : Z) => z u).
Variables (f : X -> Y) (K : X -> Z).
Local Notation cut A := (fun w => if pselect (A w) then K w else 0).

(** Source for [federer_5_2_8_integrable]: Federer 5.2.8(2),
    p. 543. Apply the truncated convolution with the Euclidean
    operator norm and the original pairing by evaluation. *)
Theorem federer_5_2_8_integrable degree rho delta M beta :
  (0 < m)%N -> 0 < m%:R+degree -> 0 < rho -> 0 < delta < 1 ->
  norm_class_zero N NZ (fun x : X => is_true (x != 0)) K ->
  kernel_positively_homogeneous degree K ->
  0 <= M -> (forall x, NY (f x) <= M) ->
  0 <= beta ->
  (forall x y, NY (f x - f y) <= beta * real_power (N (x-y)) delta) ->
  exists gamma : R, exists g : X -> Y, exists ge : R -> X -> Y,
    is_measure_subset_integral H S
      (real_total_integrand (fun x => NZ (K x))) gamma%:E /\
    is_bilinear_kernel_convolution hNY apply_operator f (cut (ball rho)) g /\
    (forall e, 0 <= e <= rho ->
      is_bilinear_kernel_convolution hNY apply_operator f
        (cut (ball rho `\` ball e)) (ge e)) /\
    (forall x, NY (g x) <=
      M * (gamma * (real_power rho (m%:R+degree) / (m%:R+degree)))) /\
    (forall x y, NY (g x - g y) <=
      (beta * (gamma * (real_power rho (m%:R+degree) / (m%:R+degree)))) *
        real_power (N (x-y)) delta) /\
    (forall tolerance, 0 < tolerance ->
      exists d, 0 < d /\ d <= rho /\
        forall e, 0 < e <= d -> forall x, NY (ge e x - g x) < tolerance).
Proof.
move=> hDim hDegree hRho hDelta hK hHom hM hBound hBeta hHolder.
have [k [basis hBasis]] :=
  hom_space_finite_basis (@coordinate_basisP R q) (@coordinate_basisP R q).
have hSepY := @finite_norm_metric_separable R Y NY hNY q
  (@coordinate_basis R q) (@coordinate_basisP R q).
have hSepZ := @finite_norm_metric_separable R Z NZ hNZ k basis hBasis.
have hComplete := @finite_norm_metric_complete R Y NY hNY q
  (@coordinate_basis R q) (@coordinate_basisP R q).
have hPair (u : Y) (z : Z) : NY (z u) <= NY u * NZ z.
  by rewrite mulrC; exact: hom_operator_norm_bound.
exact: (@homogeneous_truncated_kernel_convolution R m Y Z Y NY NZ NY
  hNY hNZ hNY apply_operator (@euclidean_kernel_evaluation_bound R q).1
  hPair f K degree rho delta M beta hDim hDegree hRho hDelta hK hHom
  hM hBound hBeta hHolder hSepY hSepZ hSepY hComplete).
Qed.
End HomogeneousOperatorConvolution.
