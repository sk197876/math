(** Federer (1969), 4.1.30, p. 388:
    every constant covector pairing of the
    actual image density is summable. Localize
    the covector near the exact compact
    image G(K), then use the derived
    finite scalar test integral and actual
    zero density outside G(W). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import NormDifferentialUP
  RealNormUP NormMetric NormOpenDomainLaws
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct ExteriorGrading AlternatingForms AlternatingPairing
  PairingLinear CurrentSpaces SmoothCompactSet LipschitzUP
  CurrentLipschitzCompactImage CurrentCompactCovectorTest
  PartialFunctionUP PartialFunctionBasic PartialFunctionExtensionUP
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP
  MeasureIntegralAlmostEquality SummableRealFunctionUP HausdorffMeasure
  CurrentRectifiableFieldUP CurrentRectifiableFieldLocus
  CurrentRectifiableImageDensity CurrentRectifiableImageDensityDomain
  CurrentRectifiableImageOutside CurrentRectifiablePairedIntegrands
  CurrentRectifiableFiniteScalarIntegrals.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [current_rectifiable_fixed_pairing_integral]: finite
    coordinate pairings of the original eta
    in 4.1.30, p. 388. Every
    total representative preserving the genuine partial
    graph has the same conclusion. Neither
    measurability nor summability of that representative
    is assumed. *)
Theorem current_rectifiable_fixed_pairing_integral
    (R:realType) (h2:(1+1:R)!=0) n nu m
    (U:set (R_n R n))
    (hU:forall x,U x->norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (K:smooth_compact_set (inner_norm_real_norm (@euclidean_inner_productP R n)) U)
    (xi:R_n R n->exterior_power (R_n R n) m)
    (G:R_n R n->R_n R nu)
    (w:R_n R nu->exterior_power (R_n R nu) m)
    (a:A_m (R_n R nu) R^o m):
  @is_current_rectifiable_field R h2 n m U K xi->
  @is_locally_metric_lipschitz R
    (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R n)))
    (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R nu))) U G->
  is_partial_function_total_extension
    (@current_rectifiable_image_density R h2 n nu m
      (current_rectifiable_field_locus xi) G xi) w->
  exists c:R,is_measure_integral (@hausdorff_measure R
    (inner_metric_space (@euclidean_inner_productP R nu)) m)
    (real_total_integrand (fun y=>pairing (w y) a)) c%:E.
Proof.
move=>hXi hLocal hW.
pose Y:=inner_metric_space (@euclidean_inner_productP R nu).
pose W:=current_rectifiable_field_locus xi.
pose Z:=G @` W.
pose H:=@hausdorff_measure R Y m.
pose hH:=@hausdorff_measure_is_measure R Y m.
pose Full:=fun _:R_n R nu=>True.
pose hFull:=fun (y:R_n R nu) (_:True)=>norm_full_domain_interior
  (inner_norm (@euclidean_inner_productP R nu)) y.
pose L:=@current_lipschitz_compact_image R n nu U Full hU G
  (fun _ _=>Logic.I) hLocal K.
have[phi hPhi]:=@current_compact_covector_test_exists R h2 nu m Full hFull L a.
have[c [_ hTarget]]:=@current_rectifiable_finite_scalar_integrals
  R h2 n nu m U hU K xi G phi hXi hLocal.
have hDomain:=@current_rectifiable_image_density_conull_domain
  R h2 n nu m U hU K xi G hXi hLocal.
have hAgreement:measure_almost_equal H
    (@current_rectifiable_image_pairing R h2 n nu m W G xi
      (@current_test_value R h2 nu Full hFull m phi))
    (real_total_integrand (fun y=>pairing (w y) a)).
  apply:(measure_almost_everywhere_mono hH _ hDomain)=>y [v hV].
  have hAt:w y=v:=@hW y v hV.
  exists (pairing v (@current_test_value R h2 nu Full hFull m phi y))%:E;split.
  - apply:(@current_rectifiable_image_pairing_graph R h2 n nu m W G xi _ y _).2.
    exists v;by split.
  - apply/real_total_integrand_graph;rewrite hAt.
    case:(pselect (Z y))=>hZY.
    + have hLY:smooth_compact_carrier L y.
        have[x hWX hXY]:=hZY.
        exists x;last exact:hXY.
        exact:(@current_rectifiable_locus_in_compact R h2 n m U K xi hXi x hWX).
      by rewrite (@hPhi y hLY).
    + have hZero:=@current_rectifiable_image_density_outside R h2 n nu m W G xi y hZY.
      have hVZero:v=0:=partial_function_single_valued hV hZero.
      by rewrite hVZero -!pairing_leftE !linear0.
exists c;exact:(measure_integral_almost_equal hH hTarget hAgreement).
Qed.
