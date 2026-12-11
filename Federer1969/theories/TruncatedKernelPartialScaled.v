(** Federer (1969), 5.2.8(1), pp. 543–544, for a kernel positively
    homogeneous of degree lambda: the sphere integrals are transformed
    to the unit sphere by the dilations mu_rho and mu_eps, which gives
    the first display of 5.2.8(1), and with y = chi(x) the estimate
    |D_i g_eps(x)| <= [kappa_0 + kappa_1 |m+lambda+delta-1|^(-1)]
      beta (rho^(m+lambda+delta-1) + eps^(m+lambda+delta-1)). *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology lra ring.
From Federer Require Import Hom TensorUP Bilinear GrassmannAbbreviations
  EuclideanInnerProduct InnerNorm InnerMetric HilbertFormCompactness FiniteCoordinates
  FiniteNormMetricPolish HomSpaceTopology HomSpaceNormTopology
  RealNormUP NormMetric CompleteMetricUP VectorDaniellHypotheses NormDifferentialUP
  NormClassOneUP NormRegularity NormedCurveDerivativeUP NormPartialDerivative
  NormBoundedBilinearUP RealPower RealPowerSuccessor EuclideanLebesgueDimensions
  MetricClosedBalls PartialFunctionBasic MeasureUP MeasurableFunctionUP
  MeasureIntegralUP MeasureSubsetIntegral MeasureIntegralUniqueness
  SummableRealFunctionUP SummableRealArithmetic HausdorffMeasure
  MeasureVectorIntegralUP ContinuousRealFunctional TotalVectorIntegralEstimate
  EssentialHomogeneityUP EssentialKernelConvolutionUP
  EssentialKernelSphereProfileIntegral EssentialKernelOperatorConvolution
  KernelAnnularIdentity KernelSphereDilation KernelSphereVectorIntegral
  HomogeneousAnnulusPolar KernelDerivativeMeanZeroHomogeneity
  TruncatedKernelPartialLemmas TruncatedKernelPartial.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section TruncatedKernelPartialScaled.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation ip := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm ip).
Local Notation hN := (inner_norm_real_norm ip).
Local Notation T := (real_norm_metric_space hN).
Local Notation ball := (fun r => @metric_closed_ball R T 0 r).
Local Notation sphere := (fun r : R => [set w : X | N w = r]).
Local Notation S := ([set u : X | N u = 1]).
Local Notation punctured := (fun w : X => is_true (w != 0)).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation hm := (euclidean_lebesgue_is_measure R m).
Local Notation H := (@hausdorff_measure R (inner_metric_space ip) (m-1)).
Local Notation hH := (@hausdorff_measure_is_measure R (inner_metric_space ip) (m-1)).
Variables U V W : lmodType R.
Variables (NU : U -> R) (NV : V -> R) (NW : W -> R).
Hypotheses (hNU : is_real_norm NU) (hNV : is_real_norm NV)
  (hNW : is_real_norm NW).
Variable B : U -> V -> W.
Hypothesis hB : bilinear B.
Hypothesis hPair : forall u v, NW (B u v) <= NU u * NV v.
Local Notation WT := (real_norm_metric_space hNW).
Local Notation cutoff L A := (fun w => if pselect (A w) then L w else 0).

(** Source for [truncated_unit_sphere_punctured]: Federer 5.2.8,
    p. 543. The unit sphere S^(m-1) lies in R^m \ {0}. *)
Local Lemma truncated_unit_sphere_punctured : S `<=` punctured.
Proof.
move=> u hu; apply/negP=> /eqP hu0; move: hu.
by rewrite /= hu0 (real_seminorm_zero hN.1) => /esym/eqP; rewrite oner_eq0.
Qed.

(** Source for [truncated_sphere_scaled]: Federer 5.2.8(1), p. 544,
    "then transform the H^(m-1) integrals by the maps mu_rho and
    mu_eps". For a kernel positively homogeneous of degree lambda, the
    H^(m-1) integral over the sphere of radius r of
    |w|^(-1) w_i <chi(x-w)-y, K(w)> equals r^(m-1+lambda) times the
    unit-sphere integral Z of <chi(x-r u)-y, u_i K(u)>, and |Z| is at
    most kappa_0 times a bound of |chi(x-r u)-y| on the unit sphere. *)
Lemma truncated_sphere_scaled (i : 'I_m) (K : X -> V) (f : X -> U)
    (lambda : R) (x : X) (y : U) (r Mb kappa0 : R) (Sr : W) :
  0 < r -> kernel_positively_homogeneous lambda K ->
  norm_class_zero N NU (fun _ => True) f ->
  norm_class_zero N NV punctured K ->
  (forall u : X, N u = 1 -> NU (f (x - r *: u) - y) <= Mb) ->
  is_measure_subset_integral H S (real_total_integrand (fun u => NV (K u))) kappa0%:E ->
  is_separable_normed_space hNW -> is_complete_metric_space WT ->
  is_measure_vector_integral H (partial_function_total (fun w =>
    ((if pselect (sphere r w) then ((N w)^-1 * w i) *: B (f (x-w) - y) (K w)
      else 0 : W) : WT))) Sr ->
  exists Z : W,
    is_measure_vector_integral H (partial_function_total (fun u : X =>
      ((if pselect (S u) then u i *: B (f (x - r *: u) - y) (K u) else 0 : W)
        : WT))) Z /\
    NW Z <= Mb * kappa0 /\
    Sr = real_power r ((m-1)%N%:R + lambda) *: Z.
Proof.
move=> hr hHom hf hK hMb hkappa hSep hComplete hSr.
have [Z [hZ [hZB hF]]] := kernel_sphere_term hNU hNV hB hPair i hr hHom hf hK hMb
  hkappa hSep hComplete.
exists Z; split; first exact hZ.
split; first exact hZB.
apply: (@continuous_real_functionals_separate R W NW hNW)=> a ha.
have hSa := kernel_annular_functional_integral hSr ha.
have hEq : (fun w : X => a (if pselect (sphere r w)
      then ((N w)^-1 * w i) *: B (f (x-w) - y) (K w) else 0)) =
    (fun w : X => if pselect (sphere r w)
      then (N w)^-1 * w i * a (B (f (x-w) - y) (K w)) else 0).
  apply: funext=> w; case: (pselect (sphere r w))=> hw.
  - by rewrite linearZ.
  - exact: linear0.
rewrite hEq in hSa.
have hFa := (kernel_sphere_subset_cut_iff _ _ _ _).1 (hF a ha).
have [= hv] := measure_integral_unique hSa hFa.
by rewrite hv linearZ.
Qed.

(** Source for [truncated_kernel_partial_scaled]: Federer 5.2.8(1),
    p. 543, the first display: for K positively homogeneous of degree
    lambda, 0 < eps < rho, x in R^m and y,
    D_i g_eps(x) = A - rho^(m-1+lambda) Z_rho + eps^(m-1+lambda) Z_eps,
    where A is the integral over B(0,rho) \ B(0,eps) of
    <chi(x-w) - y, D_i K(w)> and Z_r is the H^(m-1) integral over the
    unit sphere of <chi(x - r u) - y, u_i K(u)>. The proof is on p. 544. *)
Theorem truncated_kernel_partial_scaled (i : 'I_m) (K Ki : X -> V)
    (f : X -> U) (g : X -> W) (lambda M beta delta e rho : R) (x : X) (y : U) :
  (0 < m)%N -> 0 < e -> e < rho ->
  norm_class_all_orders hN hNV punctured K ->
  kernel_positively_homogeneous lambda K ->
  (forall w, w != 0 -> has_norm_partial_derivative NV K w i (Ki w)) ->
  (forall z, NU (f z) <= M) ->
  0 < delta -> 0 <= beta ->
  (forall z z', NU (f z - f z') <= beta * real_power (N (z - z')) delta) ->
  is_separable_normed_space hNU -> is_separable_normed_space hNV ->
  is_separable_normed_space hNW ->
  is_complete_metric_space (real_norm_metric_space hNU) ->
  is_complete_metric_space WT ->
  is_bilinear_kernel_convolution hNW B f (cutoff K (ball rho `\` ball e)) g ->
  exists A Zrho Ze : W,
    is_measure_vector_integral mu (partial_function_total (fun w =>
      (B (f (x-w) - y) (cutoff Ki (ball rho `\` ball e) w) : WT))) A /\
    is_measure_vector_integral H (partial_function_total (fun u : X =>
      ((if pselect (S u) then u i *: B (f (x - rho *: u) - y) (K u) else 0 : W)
        : WT))) Zrho /\
    is_measure_vector_integral H (partial_function_total (fun u : X =>
      ((if pselect (S u) then u i *: B (f (x - e *: u) - y) (K u) else 0 : W)
        : WT))) Ze /\
    has_norm_partial_derivative NW g x i
      (A - real_power rho ((m-1)%N%:R + lambda) *: Zrho
         + real_power e ((m-1)%N%:R + lambda) *: Ze).
Proof.
move=> hm0 he heR hK hHom hKi hM hDelta hBeta hHolder hSU hSV hSW hCU hCW hg.
have [A [Srho [Se [hA [hSrho [hSe hD]]]]]] := truncated_kernel_partial_unscaled
  hB hPair x y hm0 he heR hK hKi hM hDelta hBeta hHolder hSU hSV hSW
  hCU hCW hg.
have hrho : 0 < rho := lt_trans he heR.
have hK0 : norm_class_zero N NV punctured K :=
  (norm_class_zeroP hN hNV punctured K).1 (hK 0%N).
have hf0 : norm_class_zero N NU (fun _ => True) f :=
  kernel_sphere_holder_class_zero hDelta hBeta hHolder.
have [kappa0 hkappa0] := kernel_sphere_profile_integral hNV hm0
  truncated_unit_sphere_punctured hK0.
have hMb r : forall u : X, N u = 1 -> NU (f (x - r *: u) - y) <= M + NU y.
  move=> u _; apply: le_trans (real_seminorm_triangle hNU.1 _ _) _.
  by rewrite (real_seminorm_negate hNU.1) lerD2r.
have [Zrho [hZrho [_ hSZrho]]] := truncated_sphere_scaled hrho hHom hf0 hK0
  (hMb rho) hkappa0 hSW hCW hSrho.
have [Ze [hZe [_ hSZe]]] := truncated_sphere_scaled he hHom hf0 hK0
  (hMb e) hkappa0 hSW hCW hSe.
exists A, Zrho, Ze; split; first exact hA.
split; first exact hZrho.
split; first exact hZe.
by rewrite -hSZrho -hSZe.
Qed.

(** Source for [truncated_kernel_partial_bound]: Federer 5.2.8(1),
    p. 543, the estimate
    |D_i g_eps(x)| <= [kappa_0 + kappa_1 |m+lambda+delta-1|^(-1)]
      beta (rho^(m+lambda+delta-1) + eps^(m+lambda+delta-1))
    in case m+lambda+delta-1 <> 0. Here kappa_0 is the H^(m-1)
    integral of |K| over the unit sphere, and kappa_1 is any number
    bounding the integral of |D_i K| over the unit sphere; Federer's
    kappa_1, the integral of ||DK||, is such a number. The proof on
    p. 544 takes y = chi(x), uses |chi(x-w) - chi(x)| <= beta |w|^delta,
    integrates in polar coordinates with D_i K(t u) = t^(lambda-1) D_i K(u),
    and bounds the sphere terms by beta rho^delta kappa_0 and
    beta eps^delta kappa_0. *)
Theorem truncated_kernel_partial_bound (i : 'I_m) (K Ki : X -> V)
    (f : X -> U) (g : X -> W) (lambda M beta delta e rho kappa0 kappa1 : R)
    (x : X) (v : W) :
  (0 < m)%N -> 0 < e -> e < rho ->
  norm_class_all_orders hN hNV punctured K ->
  kernel_positively_homogeneous lambda K ->
  (forall w, w != 0 -> has_norm_partial_derivative NV K w i (Ki w)) ->
  (forall z, NU (f z) <= M) ->
  0 < delta -> 0 <= beta ->
  (forall z z', NU (f z - f z') <= beta * real_power (N (z - z')) delta) ->
  is_separable_normed_space hNU -> is_separable_normed_space hNV ->
  is_separable_normed_space hNW ->
  is_complete_metric_space (real_norm_metric_space hNU) ->
  is_complete_metric_space WT ->
  is_bilinear_kernel_convolution hNW B f (cutoff K (ball rho `\` ball e)) g ->
  is_measure_subset_integral H S (real_total_integrand (fun u => NV (K u)))
    kappa0%:E ->
  (forall c : R, is_measure_subset_integral H S
    (real_total_integrand (fun u => NV (Ki u))) c%:E -> c <= kappa1) ->
  m%:R + lambda + delta - 1 != 0 ->
  has_norm_partial_derivative NW g x i v ->
  NW v <= (kappa0 + kappa1 * `|m%:R + lambda + delta - 1|^-1) * beta *
    (real_power rho (m%:R + lambda + delta - 1) +
     real_power e (m%:R + lambda + delta - 1)).
Proof.
move=> hm0 he heR hK hHom hKi hM hDelta hBeta hHolder hSU hSV hSW hCU hCW hg.
move=> hkappa0 hkappa1 hs hv.
have [A [Srho [Se [hA [hSrho [hSe hD]]]]]] := truncated_kernel_partial_unscaled
  hB hPair x (f x) hm0 he heR hK hKi hM hDelta hBeta hHolder hSU hSV hSW
  hCU hCW hg.
have hvE : v = A - Srho + Se := norm_partial_derivative_unique hNW hv hD.
have hrho : 0 < rho := lt_trans he heR.
have hK0 : norm_class_zero N NV punctured K :=
  (norm_class_zeroP hN hNV punctured K).1 (hK 0%N).
have hKi0 := kernel_partial_derivative_smooth_class_zero hK hKi.
have hKiHom := kernel_partial_derivative_homogeneous hNV hHom hKi.
have hf0 : norm_class_zero N NU (fun _ => True) f :=
  kernel_sphere_holder_class_zero hDelta hBeta hHolder.
pose s := m%:R + lambda + delta - 1.
have hsE : m%:R + (lambda - 1) + delta = s by rewrite /s; ring.
have hs' : m%:R + (lambda - 1) + delta != 0 by rewrite hsE.
(* the annulus term *)
have [k1 hk1] := kernel_sphere_profile_integral hNV hm0
  truncated_unit_sphere_punctured hKi0.
have hk1K := hkappa1 _ hk1.
have hk1N := sphere_norm_integral_nonnegative hNV hk1.
have hPolar := homogeneous_annulus_polar_integral hNV hm0 he (ltW heR) hKi0 hKiHom
  hk1 hs'.
set aA := k1 * _ in hPolar.
have haA := homogeneous_annulus_polar_bound hNV hm0 he (ltW heR) hKi0 hKiHom hk1 hs'
  hPolar.
rewrite hsE in haA.
pose P := real_power rho s.
pose Q := real_power e s.
pose inv := `|s|^-1.
have hP0 : 0 <= P := real_power_nonnegative rho s.
have hQ0 : 0 <= Q := real_power_nonnegative e s.
have hinv0 : 0 <= inv by rewrite /inv invr_ge0.
have hInt := (kernel_sphere_subset_cut_iff _ _ _ _).1 hPolar.
have hScaled := @real_total_integral_scale R X mu hm _ aA beta hInt.
have hNA : NW A <= beta * aA.
  apply: (@total_vector_integral_dominated_norm R X W NW hNW mu hm _ _ _ _ hA hScaled).
  move=> w /=; case: (pselect ((ball rho `\` ball e) w))=> hw.
  - have hH := hHolder (x - w) x.
    rewrite addrAC subrr add0r inner_normN in hH.
    have hNV0 := real_seminorm_nonnegative hNV.1 (Ki w).
    apply: le_trans (hPair _ _) _.
    rewrite mulrA; exact: (ler_wpM2r hNV0 hH).
  - by rewrite (bil0r hB) (real_seminorm_zero hNW.1) mulr0.
have hA1 : NW A <= beta * (kappa1 * inv * (P + Q)).
  apply: le_trans hNA _; apply: (ler_wpM2l hBeta).
  apply: le_trans haA _; rewrite -/P -/Q -/inv.
  apply: (ler_wpM2r (addr_ge0 hP0 hQ0)).
  exact: (ler_wpM2r hinv0 hk1K).
(* the sphere terms *)
have hSphere (r : R) (Sr : W) : 0 < r ->
    is_measure_vector_integral H (partial_function_total (fun w =>
      ((if pselect (sphere r w) then ((N w)^-1 * w i) *: B (f (x-w) - f x) (K w)
        else 0 : W) : WT))) Sr ->
    NW Sr <= beta * kappa0 * real_power r s.
  move=> hr hSr.
  have hMb (u : X) : N u = 1 -> NU (f (x - r *: u) - f x) <=
      beta * real_power r delta.
    move=> hu; have hH := hHolder (x - r *: u) x.
    rewrite addrAC subrr add0r inner_normN inner_normZ hu mulr1 in hH.
    by rewrite (gtr0_norm hr) in hH.
  have [Z [_ [hZB hSZ]]] := truncated_sphere_scaled hr hHom hf0 hK0 hMb
    hkappa0 hSW hCW hSr.
  have hk0 := sphere_norm_integral_nonnegative hNV hkappa0.
  have hpow0 := real_power_nonnegative r ((m-1)%N%:R + lambda).
  rewrite hSZ (real_seminorm_scale hNW.1) (ger0_norm hpow0).
  have hsR : s = ((m-1)%N%:R + lambda) + delta.
    by rewrite /s natrB // addrAC [_ + delta]addrAC; ring.
  have hE : real_power r (((m-1)%N%:R + lambda) + delta) =
      real_power r ((m-1)%N%:R + lambda) * real_power r delta.
    by apply: real_power_add_exponents_positive.
  rewrite hsR hE.
  have h := ler_wpM2l hpow0 hZB.
  apply: le_trans h _.
  rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
have hS1 := hSphere rho Srho hrho hSrho.
have hS2 := hSphere e Se he hSe.
rewrite -/P in hS1; rewrite -/Q in hS2.
have hTri : NW v <= NW A + NW Srho + NW Se.
  rewrite hvE; apply: le_trans (real_seminorm_triangle hNW.1 _ _) _.
  apply: lerD (le_trans (real_seminorm_triangle hNW.1 _ _) _) (lexx _).
  by rewrite (real_seminorm_negate hNW.1).
rewrite -/s -/P -/Q -/inv.
move: hTri hA1 hS1 hS2; clear; move: (NW v) (NW A) (NW Srho) (NW Se)=> a b c d.
move=> h1 h2 h3 h4; nra.
Qed.
End TruncatedKernelPartialScaled.

Section TruncatedKernelPartialOperator.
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
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation apply_operator := (fun (u : Y) (z : Z) => z u).
Local Notation YT := (real_norm_metric_space hNY).
Local Notation cutoff L A := (fun w => if pselect (A w) then L w else 0).

(** Source for [federer_5_2_8_1]: Federer 5.2.8(1), p. 543, the
    first display, with K : R^m \ {0} -> Hom(R^q, R^q) for the
    Euclidean operator norm, chi : R^m -> R^q and the pairing
    <u, z> = z(u). The proof is on p. 544. *)
Theorem federer_5_2_8_1 (i : 'I_m) (K Ki : X -> Z) (f : X -> Y) (g : X -> Y)
    (lambda M beta delta e rho : R) (x : X) (y : Y) :
  (0 < m)%N -> 0 < e -> e < rho ->
  norm_class_all_orders hN hNZ (fun w : X => is_true (w != 0)) K ->
  kernel_positively_homogeneous lambda K ->
  (forall w, w != 0 -> has_norm_partial_derivative NZ K w i (Ki w)) ->
  (forall z, NY (f z) <= M) ->
  0 < delta -> 0 <= beta ->
  (forall z z', NY (f z - f z') <= beta * real_power (N (z - z')) delta) ->
  is_bilinear_kernel_convolution hNY apply_operator f
    (cutoff K (ball rho `\` ball e)) g ->
  exists A Zrho Ze : Y,
    is_measure_vector_integral mu (partial_function_total (fun w =>
      (cutoff Ki (ball rho `\` ball e) w (f (x-w) - y) : YT))) A /\
    is_measure_vector_integral H (partial_function_total (fun u : X =>
      ((if pselect (S u) then u i *: K u (f (x - rho *: u) - y) else 0 : Y)
        : YT))) Zrho /\
    is_measure_vector_integral H (partial_function_total (fun u : X =>
      ((if pselect (S u) then u i *: K u (f (x - e *: u) - y) else 0 : Y)
        : YT))) Ze /\
    has_norm_partial_derivative NY g x i
      (A - real_power rho ((m-1)%N%:R + lambda) *: Zrho
         + real_power e ((m-1)%N%:R + lambda) *: Ze).
Proof.
move=> hm0 he heR hK hHom hKi hM hDelta hBeta hHolder hg.
have [k [basis hBasis]] :=
  hom_space_finite_basis (@coordinate_basisP R q) (@coordinate_basisP R q).
have hSepY := @finite_norm_metric_separable R Y NY hNY q
  (@coordinate_basis R q) (@coordinate_basisP R q).
have hSepZ := @finite_norm_metric_separable R Z NZ hNZ k basis hBasis.
have hComplete := @finite_norm_metric_complete R Y NY hNY q
  (@coordinate_basis R q) (@coordinate_basisP R q).
have hPair (u : Y) (z : Z) : NY (z u) <= NY u * NZ z.
  by rewrite mulrC; exact: hom_operator_norm_bound.
exact: (@truncated_kernel_partial_scaled R m Y Z Y NY NZ NY hNY hNZ hNY
  apply_operator (@euclidean_kernel_evaluation_bound R q).1 hPair i K Ki f g
  lambda M beta delta e rho x y hm0 he heR hK hHom hKi hM hDelta hBeta hHolder
  hSepY hSepZ hSepY hComplete hComplete hg).
Qed.

(** Source for [federer_5_2_8_1_bound]: Federer 5.2.8(1), p. 543,
    the estimate of |D_i g_eps(x)| in case m+lambda+delta-1 <> 0,
    for the Euclidean operator norm and the pairing by evaluation. *)
Theorem federer_5_2_8_1_bound (i : 'I_m) (K Ki : X -> Z) (f : X -> Y) (g : X -> Y)
    (lambda M beta delta e rho kappa0 kappa1 : R) (x : X) (v : Y) :
  (0 < m)%N -> 0 < e -> e < rho ->
  norm_class_all_orders hN hNZ (fun w : X => is_true (w != 0)) K ->
  kernel_positively_homogeneous lambda K ->
  (forall w, w != 0 -> has_norm_partial_derivative NZ K w i (Ki w)) ->
  (forall z, NY (f z) <= M) ->
  0 < delta -> 0 <= beta ->
  (forall z z', NY (f z - f z') <= beta * real_power (N (z - z')) delta) ->
  is_bilinear_kernel_convolution hNY apply_operator f
    (cutoff K (ball rho `\` ball e)) g ->
  is_measure_subset_integral H S (real_total_integrand (fun u => NZ (K u)))
    kappa0%:E ->
  (forall c : R, is_measure_subset_integral H S
    (real_total_integrand (fun u => NZ (Ki u))) c%:E -> c <= kappa1) ->
  m%:R + lambda + delta - 1 != 0 ->
  has_norm_partial_derivative NY g x i v ->
  NY v <= (kappa0 + kappa1 * `|m%:R + lambda + delta - 1|^-1) * beta *
    (real_power rho (m%:R + lambda + delta - 1) +
     real_power e (m%:R + lambda + delta - 1)).
Proof.
move=> hm0 he heR hK hHom hKi hM hDelta hBeta hHolder hg hk0 hk1 hs hv.
have [k [basis hBasis]] :=
  hom_space_finite_basis (@coordinate_basisP R q) (@coordinate_basisP R q).
have hSepY := @finite_norm_metric_separable R Y NY hNY q
  (@coordinate_basis R q) (@coordinate_basisP R q).
have hSepZ := @finite_norm_metric_separable R Z NZ hNZ k basis hBasis.
have hComplete := @finite_norm_metric_complete R Y NY hNY q
  (@coordinate_basis R q) (@coordinate_basisP R q).
have hPair (u : Y) (z : Z) : NY (z u) <= NY u * NZ z.
  by rewrite mulrC; exact: hom_operator_norm_bound.
exact: (@truncated_kernel_partial_bound R m Y Z Y NY NZ NY hNY hNZ hNY
  apply_operator (@euclidean_kernel_evaluation_bound R q).1 hPair i K Ki f g
  lambda M beta delta e rho kappa0 kappa1 x v hm0 he heR hK hHom hKi hM hDelta
  hBeta hHolder hSepY hSepZ hSepY hComplete hComplete hg hk0 hk1 hs hv).
Qed.
End TruncatedKernelPartialOperator.
