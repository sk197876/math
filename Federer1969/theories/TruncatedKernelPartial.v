(** Federer (1969), 5.2.8(1), pp. 543–544: the partial derivatives
    of the truncated convolutions
    g_eps(x) = int_{B(0,rho) \ B(0,eps)} <chi(x-w), K(w)> dL^m w
    for 0 < eps < rho, in the unscaled form in which the sphere
    integrals are taken over the spheres of radius rho and eps with
    respect to H^(m-1). No homogeneity of the kernel is assumed. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology lra ring.
From Federer Require Import Hom TensorUP Bilinear GrassmannAbbreviations
  EuclideanInnerProduct InnerNorm InnerMetric HilbertFormCompactness FiniteCoordinates
  RealNormUP NormMetric CompleteMetricUP VectorDaniellHypotheses NormDifferentialUP
  NormClassOneUP NormRegularity NormedCurveDerivativeUP NormPartialDerivative
  NormBoundedBilinearUP RealPower EuclideanLebesgueDimensions MetricClosedBalls
  PartialFunctionBasic MeasureUP MeasurableFunctionUP LocallyIntegrableVectorFieldUP
  MeasureIntegralUP MeasureSubsetIntegral SummableRealFunctionUP HausdorffMeasure
  MeasureVectorIntegralUP EssentialKernelConvolutionUP
  TruncatedSmoothInputPartial KernelAnnularIdentity HolderRegularization
  PartialDerivativeUniformLimit KernelSphereVectorIntegral
  KernelDerivativeMeanZeroHomogeneity TruncatedKernelPartialLemmas.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [truncated_kernel_partial_rearrange]: Federer
    5.2.8(1), p. 544, supporting the comparison of the three terms of
    the first display for two inputs. *)
Lemma truncated_kernel_partial_rearrange (R : realType) (Y : lmodType R)
    (a b c a' b' c' : Y) :
  a - b + c - (a' - b' + c') = (a - a') - (b - b') + (c - c').
Proof.
rewrite opprD addrACA; congr (_ + _).
by rewrite !opprD !opprK addrACA.
Qed.

(** Source for [truncated_kernel_partial_choice]: Federer 5.2.8(1),
    p. 544, supporting the choice of the integrals for every point x
    and every regularised input. *)
Lemma truncated_kernel_partial_choice (A C : Type) (P : A -> C -> Prop) :
  (forall a, exists c, P a c) -> exists F : A -> C, forall a, P a (F a).
Proof. by move=> h; have [F hF] := choice h; exists F. Qed.

Section TruncatedKernelPartial.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation ip := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm ip).
Local Notation hN := (inner_norm_real_norm ip).
Local Notation T := (real_norm_metric_space hN).
Local Notation ball := (fun r => @metric_closed_ball R T 0 r).
Local Notation sphere := (fun r : R => [set w : X | N w = r]).
Local Notation punctured := (fun w : X => is_true (w != 0)).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation H := (@hausdorff_measure R (inner_metric_space ip) (m-1)).
Local Notation E i := (@coordinate_basis R m i).
Variables U V W : lmodType R.
Variables (NU : U -> R) (NV : V -> R) (NW : W -> R).
Hypotheses (hNU : is_real_norm NU) (hNV : is_real_norm NV)
  (hNW : is_real_norm NW).
Variable B : U -> V -> W.
Hypothesis hB : bilinear B.
Hypothesis hPair : forall u v, NW (B u v) <= NU u * NV v.
Local Notation WT := (real_norm_metric_space hNW).
Local Notation cutoff L A := (fun w => if pselect (A w) then L w else 0).

(** Source for [truncated_kernel_partial_shift_class_zero]: Federer
    5.2.8(1), p. 544. The translate [z |-> chi(z) - y] of a
    continuous input is continuous. *)
Local Lemma truncated_kernel_partial_shift_class_zero (g : X -> U) (y : U) :
  norm_class_zero N NU (fun _ => True) g ->
  norm_class_zero N NU (fun _ => True) (fun z => g z - y).
Proof.
move=> hg a _; have [hI hc] := hg a Logic.I; split=> // e he.
have [d [hd hd']] := hc e he; exists d; split=> // h _ hh.
rewrite opprB addrA subrK; exact: hd' h Logic.I hh.
Qed.

(** Source for [truncated_kernel_partial_sphere_form]: Federer
    5.2.8(1), p. 544. The sphere integrand
    |w|^(-1) w_i <chi(x-w)-y, K(w)> restricted to a set equals the
    pairing of chi(x-w)-y with the restricted field |w|^(-1) w_i K(w). *)
Local Lemma truncated_kernel_partial_sphere_form (P : set X) (g : X -> U)
    (c : X -> R) (K : X -> V) (S : W) :
  is_measure_vector_integral H (partial_function_total (fun w =>
    ((if pselect (P w) then c w *: B (g w) (K w) else 0 : W) : WT))) S ->
  is_measure_vector_integral H (partial_function_total (fun w =>
    (B (g w) (if pselect (P w) then c w *: K w else 0) : WT))) S.
Proof.
have hEq : (fun w => (B (g w) (if pselect (P w) then c w *: K w else 0) : WT)) =
    (fun w => ((if pselect (P w) then c w *: B (g w) (K w) else 0 : W) : WT)).
  apply: funext=> w; case: (pselect (P w))=> hw.
  - exact: (bilZr hB).
  - exact: (bil0r hB).
by rewrite hEq.
Qed.

(** Source for [truncated_kernel_partial_unscaled]: Federer 5.2.8(1),
    p. 543, the first display before the change to the unit sphere,
    for an arbitrary kernel K of class infinity on R^m \ {0} with
    partial derivative D_i K, a bounded input chi satisfying a Hölder
    condition, 0 < eps < rho, x in R^m and y. The derivative D_i g_eps(x)
    equals A - S_rho + S_eps, where A is the integral over
    B(0,rho) \ B(0,eps) of <chi(x-w) - y, D_i K(w)> and S_r is the
    H^(m-1) integral over the sphere of radius r of
    |w|^(-1) w_i <chi(x-w) - y, K(w)>. The proof on p. 544 treats a
    smooth input by 4.5.6 and obtains the general case by
    regularisation: the regularised inputs converge uniformly, so the
    convolutions converge and the three terms converge uniformly in x. *)
Theorem truncated_kernel_partial_unscaled (i : 'I_m) (K Ki : X -> V)
    (f : X -> U) (g : X -> W) (M beta delta e rho : R) (x : X) (y : U) :
  (0 < m)%N -> 0 < e -> e < rho ->
  norm_class_all_orders hN hNV punctured K ->
  (forall w, w != 0 -> has_norm_partial_derivative NV K w i (Ki w)) ->
  (forall z, NU (f z) <= M) ->
  0 < delta -> 0 <= beta ->
  (forall z z', NU (f z - f z') <= beta * real_power (N (z - z')) delta) ->
  is_separable_normed_space hNU -> is_separable_normed_space hNV ->
  is_separable_normed_space hNW ->
  is_complete_metric_space (real_norm_metric_space hNU) ->
  is_complete_metric_space WT ->
  is_bilinear_kernel_convolution hNW B f (cutoff K (ball rho `\` ball e)) g ->
  exists A Srho Se : W,
    is_measure_vector_integral mu (partial_function_total (fun w =>
      (B (f (x-w) - y) (cutoff Ki (ball rho `\` ball e) w) : WT))) A /\
    is_measure_vector_integral H (partial_function_total (fun w =>
      ((if pselect (sphere rho w) then ((N w)^-1 * w i) *: B (f (x-w) - y) (K w)
        else 0 : W) : WT))) Srho /\
    is_measure_vector_integral H (partial_function_total (fun w =>
      ((if pselect (sphere e w) then ((N w)^-1 * w i) *: B (f (x-w) - y) (K w)
        else 0 : W) : WT))) Se /\
    has_norm_partial_derivative NW g x i (A - Srho + Se).
Proof.
move=> hm0 he heR hK hKi hM hDelta hBeta hHolder hSU hSV hSW hCU hCW hg.
have hrho : 0 < rho := lt_trans he heR.
have hK0 : norm_class_zero N NV punctured K :=
  (norm_class_zeroP hN hNV punctured K).1 (hK 0%N).
have hKi0 := kernel_partial_derivative_smooth_class_zero hK hKi.
have hf0 : norm_class_zero N NU (fun _ => True) f :=
  kernel_sphere_holder_class_zero hDelta hBeta hHolder.
have hBnd : norm_bounded_bilinear NU NV NW B.
  split; first exact hB.
  exists 1; split; first exact ler01.
  by move=> u v; rewrite mul1r.
(* the regularised inputs *)
have [fk [hfk hfkM _ _ hfkU]] := holder_regularization hCU hDelta hBeta hM hHolder.
have hfk0 k : norm_class_zero N NU (fun _ => True) (fk k).
  have [D hD] := (norm_class_firstP hN hNU setT (fk k)).1 (hfk k 1%N).
  exact: (norm_class_one_zero hD).
have hfki k : exists F : X -> U, forall z,
    has_norm_partial_derivative NU (fk k) z i (F z).
  apply: (@truncated_kernel_partial_choice X U (fun z v => has_norm_partial_derivative NU (fk k) z i v))=> z.
  have [D hD] := (norm_class_firstP hN hNU setT (fk k)).1 (hfk k 1%N).
  exists (D z (E i)).
  exact: (norm_differential_partial hN hNU
    (norm_class_one_differential hD (a := z) Logic.I) i).
have [fki hfkiP] := choice hfki.
(* the convolutions of the regularised inputs and their partial derivatives *)
have hconv k : exists gq : (X -> W) * (X -> W),
    [/\ is_bilinear_kernel_convolution hNW B (fk k)
          (cutoff K (ball rho `\` ball e)) gq.1,
        is_bilinear_kernel_convolution hNW B (fki k)
          (cutoff K (ball rho `\` ball e)) gq.2 &
        forall z, has_norm_partial_derivative NW gq.1 z i (gq.2 z)].
  have [g1 [q1 [h1 [h2 h3]]]] := truncated_smooth_input_exists rho he hBnd hK0
    (hfk k 1%N) (hfkiP k) hSU hSV hSW hCW.
  by exists (g1, q1).
have [GQ hGQ] := choice hconv.
(* the truncated kernels and their norm integrals *)
have [CK hCK] := truncated_kernel_bounded hNV rho he hK0.
have [CKi hCKi] := truncated_kernel_bounded hNV rho he hKi0.
have hLocK := bounded_kernel_locally_integrable
  (truncated_kernel_measurable hNV rho e hK0) hCK.
have hLocKi := bounded_kernel_locally_integrable
  (truncated_kernel_measurable hNV rho e hKi0) hCKi.
have hOffK w : rho < N w -> cutoff K (ball rho `\` ball e) w = 0.
  exact: truncated_kernel_vanishes.
have hOffKi w : rho < N w -> cutoff Ki (ball rho `\` ball e) w = 0.
  exact: truncated_kernel_vanishes.
have [aK haK] := truncated_ball_norm_integral rho hLocK.
have [aKi haKi] := truncated_ball_norm_integral rho hLocKi.
have [kr hkr] := truncated_sphere_kernel_norm_integral hNV hm0 hrho hK0.
have [ke hke] := truncated_sphere_kernel_norm_integral hNV hm0 he hK0.
(* the three terms exist for every bounded continuous input *)
have hAex (h0 : X -> U) : norm_class_zero N NU (fun _ => True) h0 ->
    exists A0 : X -> W, forall z, is_measure_vector_integral mu
      (partial_function_total (fun w =>
        (B (h0 (z-w) - y) (cutoff Ki (ball rho `\` ball e) w) : WT))) (A0 z).
  move=> hh0; apply: (@truncated_kernel_partial_choice X W (fun z v => is_measure_vector_integral mu
    (partial_function_total (fun w =>
      (B (h0 (z-w) - y) (cutoff Ki (ball rho `\` ball e) w) : WT))) v))=> z.
  exact: (compact_kernel_convolution_at_exists z hBnd hOffKi
    (truncated_kernel_partial_shift_class_zero y hh0) hSU hSV hSW hCW hLocKi).
have hSex (r : R) (h0 : X -> U) : 0 < r ->
    norm_class_zero N NU (fun _ => True) h0 -> (forall z, NU (h0 z) <= M) ->
    exists S0 : X -> W, forall z, is_measure_vector_integral H
      (partial_function_total (fun w =>
        ((if pselect (sphere r w) then ((N w)^-1 * w i) *: B (h0 (z-w) - y) (K w)
          else 0 : W) : WT))) (S0 z).
  move=> hr hh0 hh0M; apply: (@truncated_kernel_partial_choice X W (fun z v => is_measure_vector_integral H
    (partial_function_total (fun w =>
      ((if pselect (sphere r w) then ((N w)^-1 * w i) *: B (h0 (z-w) - y) (K w)
        else 0 : W) : WT))) v))=> z.
  exact: (truncated_sphere_vector_integral_exists hNU hNV hB hPair i z y hm0 hr hK0 hh0
    hh0M hSW hCW).
have [Af hAf] := hAex f hf0.
have [Srf hSrf] := hSex rho f hrho hf0 hM.
have [Sef hSef] := hSex e f he hf0 hM.
have [Ak hAk] := choice (fun k => hAex (fk k) (hfk0 k)).
have [Srk hSrk] := choice (fun k => hSex rho (fk k) hrho (hfk0 k) (hfkM k)).
have [Sek hSek] := choice (fun k => hSex e (fk k) he (hfk0 k) (hfkM k)).
(* the identity for the regularised inputs *)
have hId k z : (GQ k).2 z = Ak k z - Srk k z + Sek k z.
  have [_ hq _] := hGQ k.
  exact: (kernel_annular_identity hB hPair hm0 he heR (hfk k) (hfkiP k) hK hKi
    (hq z) (hAk k z)
    (truncated_kernel_partial_sphere_form (hSek k z))
    (truncated_kernel_partial_sphere_form (hSrk k z))).
pose q z := Af z - Srf z + Sef z.
have hPartial : forall z, has_norm_partial_derivative NW g z i (q z).
  apply: (partial_derivative_uniform_limit hNW (gk := fun k => (GQ k).1)
    (qk := fun k => (GQ k).2)).
  - by move=> k z; have [_ _ h] := hGQ k; exact: h z.
  - move=> z t ht.
    pose eps := t / (`|aK| + 1).
    have heps : 0 < eps by rewrite divr_gt0 // ltr_wpDl.
    have [k0 hk0] := hfkU eps heps.
    exists k0=> k hk.
    have [h1 _ _] := hGQ k.
    have hD := truncated_annulus_difference hNV hB hPair (g1 := fk k) (g2 := f) hOffK
      haK (fun z' => ltW (hk0 k hk z')) (h1 z) (hg z).
    apply: le_lt_trans hD _.
    have hle : eps * aK <= eps * `|aK| := ler_wpM2l (ltW heps) (ler_norm aK).
    apply: le_lt_trans hle _.
    rewrite /eps -mulrA gtr_pMr // mulrC ltr_pdivrMr; last by rewrite ltr_wpDl.
    by rewrite mul1r ltrDl.
  - move=> t ht.
    pose c := `|aKi| + `|kr| + `|ke| + 1.
    have hc : 0 < c by rewrite /c ltr_wpDl // !addr_ge0.
    pose eps := t / c.
    have heps : 0 < eps by rewrite divr_gt0.
    have [k0 hk0] := hfkU eps heps.
    exists k0=> k hk z.
    have hClose z' : NU (fk k z' - f z') <= eps := ltW (hk0 k hk z').
    have hCloseY z' : NU ((fk k z' - y) - (f z' - y)) <= eps.
      by rewrite opprB addrA subrK; exact: hClose.
    have hA := truncated_annulus_difference hNV hB hPair
      (g1 := fun z' => fk k z' - y) (g2 := fun z' => f z' - y) hOffKi haKi
      hCloseY (hAk k z) (hAf z).
    have hSr := truncated_sphere_difference hNV hB hPair hkr hClose (hSrk k z) (hSrf z).
    have hSe := truncated_sphere_difference hNV hB hPair hke hClose (hSek k z) (hSef z).
    rewrite hId /q truncated_kernel_partial_rearrange.
    have hTri := real_seminorm_triangle hNW.1.
    have hNeg := real_seminorm_negate hNW.1.
    apply: le_lt_trans (hTri _ _) _.
    apply: le_lt_trans (lerD (hTri _ _) (lexx _)) _.
    rewrite hNeg.
    have hSum : eps * aKi + eps * kr + eps * ke <= eps * (c - 1).
      rewrite /c addrK -!mulrDr; apply: (ler_wpM2l (ltW heps)).
      by apply: lerD; [apply: lerD|]; exact: ler_norm.
    apply: le_lt_trans (lerD (lerD hA hSr) hSe) _.
    apply: le_lt_trans hSum _.
    rewrite /eps mulrBr mulr1 [t / c * c]mulrC mulrCA mulfV ?gt_eqF // mulr1.
    by rewrite ltrBlDr ltrDl.
exists (Af x), (Srf x), (Sef x); split; first exact: hAf x.
split; first exact: hSrf x.
split; first exact: hSef x.
exact: hPartial x.
Qed.
End TruncatedKernelPartial.
