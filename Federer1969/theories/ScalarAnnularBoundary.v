(** Federer (1969), 5.2.8(1), p. 544: the scalar annular
    integration-by-parts identity used before changing the
    boundary variables to the unit sphere. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions classical_sets
  reals constructive_ereal topology lra.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  NormClassOneUP NormRegularity InnerNorm InnerMetric HilbertFormCompactness
  GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct EuclideanOneCoordinate
  MetricClosedBalls EuclideanNormClosedBalls EuclideanLebesgueDimensions
  HausdorffMeasure MeasureIntegralUP MeasureSubsetIntegral SummableRealFunctionUP
  RealSubsetIntegralAgreement AlternatingForms AlternatingZero
  CurrentCoefficientNorms CurrentSpaces CurrentZeroCovectorMaps SmoothTestSpaces SmoothTestEvaluation
  SmoothFunctionSupport SmoothCompactSet CompactCoordinateTest
  ScalarLineAnnularBoundary ScalarBallBoundaryFlux ScalarBallAnnularBoundary
  AnnularCutoffSealed EssentialKernelCompactApproximation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ScalarAnnularBoundary.
Variable R : realType.
Hypothesis h2 : (1+1:R) != 0.

Section CompactTest.
Variable m : nat.
Local Notation n := m.+1.
Local Notation X := (R_n R n).
Local Notation ip := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm ip).
Local Notation hNX := (inner_norm_real_norm ip).
Local Notation T := (real_norm_metric_space hNX).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun x (_ : True) => @norm_full_domain_interior R X NX x).
Local Notation NS := (fun t : R^o => `|t|).
Local Notation hNS := (@scalar_absolute_value_norm R).
Local Notation TE := (@current_test_space R h2 n Full hFull 0).
Local Notation theta := (@current_test_value R h2 n Full hFull 0).
Local Notation mu := (@euclidean_lebesgue_measure R n).
Local Notation H := (@hausdorff_measure R (inner_metric_space ip) m).
Local Notation B := (fun r => @metric_closed_ball R T 0 r).
Local Notation S := (fun r => [set w : X | NX w = r]).
Local Notation E i := (@coordinate_basis R n i).

(** Source for [scalar_test_annular_derivative_integral]: the
    first displayed equality in the proof of Federer 5.2.8(1),
    p. 544, for an original compact smooth scalar test. The
    outward normal of the annulus gives the outer sphere term
    minus the inner sphere term. *)
Theorem scalar_test_annular_derivative_integral (i : 'I_n) (phi : TE)
    (D : X -> Hom X R^o) e rho :
  0 < e -> e < rho ->
  is_norm_class_one_field NX NS Full (fun x => zero_form_value (theta phi x)) D ->
  exists a b : R,
    is_measure_subset_integral mu (B rho `\` B e)
      (real_total_integrand (fun w => D w (E i))) (b-a)%:E /\
    is_measure_subset_integral H (S e)
      (real_total_integrand (fun w => (NX w)^-1 * w i * zero_form_value (theta phi w))) a%:E /\
    is_measure_subset_integral H (S rho)
      (real_total_integrand (fun w => (NX w)^-1 * w i * zero_form_value (theta phi w))) b%:E.
Proof.
case: m i phi D => [|k] i phi D he heR hD.
- rewrite (ord1 i).
  pose f x := zero_form_value (@current_test_value R h2 1
    (fun _=>True) (fun x (_:True)=>norm_full_domain_interior
      (inner_norm (@euclidean_inner_productP R 1)) x) 0 phi x).
  pose hE := @current_smooth_space_laws R h2 1
    (fun _=>True) (fun x (_:True)=>norm_full_domain_interior
      (inner_norm (@euclidean_inner_productP R 1)) x) 0.
  have [K hK] := smooth_test_support_bound hE phi.
  have hOff x : ~ smooth_compact_carrier K x -> f x = 0.
    move=>hx.
    have hZero := (smooth_function_compact_support_iff hE K (smooth_test_inclusion hE phi)).1 hK.
    change (@current_zero_form_coefficient R 1
      (smooth_test_value hE phi x) = 0).
    by rewrite /smooth_test_value (hZero x hx) linear0.
  exists (f (@euclidean_one_embed R e) - f (@euclidean_one_embed R (-e))),
    (f (@euclidean_one_embed R rho) - f (@euclidean_one_embed R (-rho))).
  split.
  + exact: (@scalar_line_annular_derivative_integral R f D K hD hOff e rho he heR).
  + split; apply: scalar_line_boundary_integral; [exact he|exact: lt_trans he heR].
- apply: (@scalar_ball_annular_derivative_integral R k
    (fun x => zero_form_value (@current_test_value R h2 k.+2
      (fun _=>True) (fun x (_:True)=>norm_full_domain_interior
        (inner_norm (@euclidean_inner_productP R k.+2)) x) 0 phi x))
    D i _ e rho he heR).
  move=>r hr; exact: (@scalar_ball_boundary_flux R h2 k r i phi D hr hD).
Qed.

(** Source for [scalar_annular_derivative_integral]: the scalar
    boundary formula in Federer 5.2.8(1), p. 544, after inserting
    a cutoff equal to one near the closed outer ball. It applies
    to every smooth scalar field, with its actual differential. *)
Theorem scalar_annular_derivative_integral (i : 'I_n) (f : X -> R^o)
    (D : X -> Hom X R^o) e rho :
  0 < e -> e < rho ->
  norm_class_all_orders hNX hNS Full f ->
  (forall x, has_norm_differential NX NS Full f x (D x)) ->
  exists a b : R,
    is_measure_subset_integral mu (B rho `\` B e)
      (real_total_integrand (fun w => D w (E i))) (b-a)%:E /\
    is_measure_subset_integral H (S e)
      (real_total_integrand (fun w => (NX w)^-1 * w i * f w)) a%:E /\
    is_measure_subset_integral H (S rho)
      (real_total_integrand (fun w => (NX w)^-1 * w i * f w)) b%:E.
Proof.
move=>he heR hClass hD.
pose K := @Build_smooth_compact_set R X NX hNX Full (B rho)
  (fun _ _ => Logic.I) (@euclidean_norm_closed_ball_compact R n 0 rho).
have [phi [P [hP hOn]]] := @compact_scalar_test_replacement R h2 n f D K hClass hD.
have [a [b [hShell [hInner hOuter]]]] :=
  @scalar_test_annular_derivative_integral i phi P e rho he heR hP.
have hBall r (hr : r <= rho) x : S r x -> B rho x.
  move=> hx; change (NX x = r) in hx.
  change (NX (0-x) <= rho).
  by rewrite sub0r (real_seminorm_negate hNX.1) hx.
exists a, b; split.
- apply: (@real_subset_integral_agreement R X mu (B rho `\` B e) _ _ _ _ hShell).
  by move=>x [hx _]; rewrite (hOn x hx).2.
- split.
  + apply: (@real_subset_integral_agreement R X H (S e) _ _ _ _ hInner).
    by move=>x hx; rewrite (hOn x (hBall e (ltW heR) x hx)).1.
  + apply: (@real_subset_integral_agreement R X H (S rho) _ _ _ _ hOuter).
    by move=>x hx; rewrite (hOn x (hBall rho (lexx rho) x hx)).1.
Qed.

(** Source for [scalar_punctured_annular_derivative_integral]:
    the boundary equality of Federer 5.2.8(1), p. 544, for the
    smooth field θ on the punctured space. The cutoff from
    the proof of 5.2.7, p. 542, preserves both θ and its
    differential on the entire annulus and its spheres. *)
Theorem scalar_punctured_annular_derivative_integral (i : 'I_n) (f : X -> R^o)
    (D : X -> Hom X R^o) e rho :
  0 < e -> e < rho ->
  norm_class_all_orders hNX hNS (fun x => x != 0) f ->
  (forall x, x != 0 -> has_norm_differential NX NS (fun w => w != 0) f x (D x)) ->
  exists a b : R,
    is_measure_subset_integral mu (B rho `\` B e)
      (real_total_integrand (fun w => D w (E i))) (b-a)%:E /\
    is_measure_subset_integral H (S e)
      (real_total_integrand (fun w => (NX w)^-1 * w i * f w)) a%:E /\
    is_measure_subset_integral H (S rho)
      (real_total_integrand (fun w => (NX w)^-1 * w i * f w)) b%:E.
Proof.
move=>he heR hClass hD.
pose t := (2^-1 : R).
have hT : 0 < t < 1 by rewrite /t invr_gt0 ltr0n /= invf_lt1 ?ltr0n // ltr1n.
have hrho : 0 < rho := lt_trans he heR.
have hs : 0 < rho + 1 by lra.
have hSmall : 0 < e / 2 by rewrite divr_gt0 // ltr0n.
have hLess : e / 2 < e.
  rewrite ltr_pdivrMr; [lra | by rewrite ltr0n].
have hCut := @AnnularCutoff.laws R X (@euclidean_inner_product R n) ip n
  (@coordinate_basis R n) (@coordinate_basisP R n) t hT.
have [F [P [hF [hP [_ [hAgree _]]]]]] :=
  @essential_kernel_compact_approximation R n R^o NS hNS f D t _ (rho+1) _
    (e/2) (andP hT).1 hs hSmall hCut hClass hD.
have [a [b [hShell [hInner hOuter]]]] :=
  @scalar_annular_derivative_integral i F P e rho he heR hF hP.
have hBallE r x : B r x <-> NX x <= r.
  change (NX (0-x) <= r <-> NX x <= r).
  by rewrite sub0r (real_seminorm_negate hNX.1).
have hOn x : e <= NX x -> NX x <= rho -> F x = f x /\ P x = D x.
  move=> hx hy; apply: hAgree; first by lra.
  exact: lt_le_trans hLess hx.
exists a, b; split.
- apply: (@real_subset_integral_agreement R X mu (B rho `\` B e) _ _ _ _ hShell).
  move=>x [hx hxE].
  have hLower : e <= NX x.
    apply: ltW; rewrite ltNge; apply/negP=>hx'.
    exact: hxE ((hBallE e x).2 hx').
  by rewrite (hOn x hLower ((hBallE rho x).1 hx)).2.
- split.
  + apply: (@real_subset_integral_agreement R X H (S e) _ _ _ _ hInner).
    move=>x hx; change (NX x = e) in hx.
    have hLower : e <= NX x by rewrite hx.
    have hUpper : NX x <= rho by rewrite hx; exact: ltW heR.
    by rewrite (hOn x hLower hUpper).1.
  + apply: (@real_subset_integral_agreement R X H (S rho) _ _ _ _ hOuter).
    move=>x hx; change (NX x = rho) in hx.
    have hLower : e <= NX x by rewrite hx; exact: ltW heR.
    have hUpper : NX x <= rho by rewrite hx.
    by rewrite (hOn x hLower hUpper).1.
Qed.
End CompactTest.
End ScalarAnnularBoundary.
