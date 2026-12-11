(** Federer (1969), 4.1.30, p. 388:
    after the undefined normalized summands have a
    null target image, finite Hausdorff source measure
    gives a finite nonzero fibre almost everywhere.
    This supplies the exact original full-fibre
    density domain without requiring countable full fibres. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness SmoothCompactSet GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  ExteriorGrading LipschitzUP PartialFunctionUP MeasureUP
  MeasureAlmostUP MeasureAlmostBasic HausdorffMeasure MappingMultiplicity
  EuclideanFiniteMassMultiplicity CurrentAreaFibreFiniteCarrier
  CurrentRectifiableNormalisedImageUP CurrentRectifiableNormalisedImageSealed
  CurrentRectifiableImageDensity CurrentRectifiableUndefinedImage
  CurrentRectifiableFieldUP CurrentRectifiableFieldLocus CurrentLipschitzGlobalPlateau LipschitzBasic.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [current_rectifiable_image_density_conull_from_undefined_image]:
    the full-fibre existence step in 4.1.30,
    p. 388. The separate chart reduction
    must prove the stated exceptional-image nullity;
    it is not assumed by the final
    image-current theorem. Defined zero summands off
    W remain part of each original fibre. *)
Theorem current_rectifiable_image_density_conull_from_undefined_image
    (R:realType) (h2:(1+1:R)!=0) n nu m
    (W:set (R_n R n)) (G:R_n R n->R_n R nu)
    (xi:R_n R n->exterior_power (R_n R n) m):
  measure_measurable (@hausdorff_measure R
    (inner_metric_space (@euclidean_inner_productP R n)) m) W->
  (@hausdorff_measure R (inner_metric_space (@euclidean_inner_productP R n)) m W < +oo)%E->
  @is_metric_lipschitz R
    (inner_metric_space (@euclidean_inner_productP R n))
    (inner_metric_space (@euclidean_inner_productP R nu)) setT G->
  @hausdorff_measure R (inner_metric_space (@euclidean_inner_productP R nu)) m
    (G @` (~` partial_function_domain
      (@CurrentRectifiableNormalisedImage.value R n nu m W G xi)))=0->
  measure_almost_everywhere
    (@hausdorff_measure R (inner_metric_space (@euclidean_inner_productP R nu)) m)
    (partial_function_domain (@current_rectifiable_image_density R h2 n nu m W G xi)).
Proof.
move=>hW hFinite hLip hBadImage.
pose X:=R_n R n.
pose Y:=R_n R nu.
pose u:=@CurrentRectifiableNormalisedImage.value R n nu m W G xi.
pose H:=@hausdorff_measure R (inner_metric_space (@euclidean_inner_productP R nu)) m.
pose hH:=@hausdorff_measure_is_measure R (inner_metric_space (@euclidean_inner_productP R nu)) m.
have hOutside:measure_almost_everywhere H (~` (G @` (~` partial_function_domain u))).
  by rewrite /measure_almost_everywhere setCK.
have hMultiplicity:=(@euclidean_finite_mass_multiplicity R n nu m G W hLip hW hFinite).2.
apply:(measure_almost_everywhere_mono hH _
  (measure_almost_everywhere_and hH hOutside hMultiplicity))=>y [hY hCount].
have hOff x:~W x->partial_function_graph u x 0.
  move=>hX;apply:(@CurrentRectifiableNormalisedImage.laws R n nu m W G xi x 0).2.
  left;by split.
have hDomain x:G x=y->partial_function_domain u x.
  move=>hPoint;apply:contrapT=>hUndefined.
  apply: hY; exists x; first exact: hUndefined.
  exact: hPoint.
have[eta hSum]:=@current_area_fibre_finite_multiplicity_exists R h2 X nu m
  G u W y hOff hDomain hCount.
exists eta;exact:(@current_rectifiable_image_density_graph R h2 n nu m W G xi y eta).2 hSum.
Qed.

(** Source for [current_rectifiable_image_density_conull_domain]: the
    actual full-fibre eta in 4.1.30,
    p. 388, is defined almost everywhere
    from the original simple-tangent field and locally
    Lipschitz G. Source and singular-image exclusions
    are derived before the finite-carrier sum. No
    normalized value is assigned where its Jacobian is zero. *)
Theorem current_rectifiable_image_density_conull_domain (R:realType)
    (h2:(1+1:R)!=0) n nu m
    (U:set (R_n R n))
    (hU:forall x,U x->norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (K:smooth_compact_set (inner_norm_real_norm (@euclidean_inner_productP R n)) U)
    (xi:R_n R n->exterior_power (R_n R n) m)
    (G:R_n R n->R_n R nu):
  @is_current_rectifiable_field R h2 n m U K xi->
  @is_locally_metric_lipschitz R
    (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R n)))
    (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R nu))) U G->
  measure_almost_everywhere
    (@hausdorff_measure R (inner_metric_space (@euclidean_inner_productP R nu)) m)
    (partial_function_domain (@current_rectifiable_image_density R h2 n nu m
      (current_rectifiable_field_locus xi) G xi)).
Proof.
move=>hXi hLocal.
pose W:=current_rectifiable_field_locus xi.
have[F [N [L [_ [hKN [_ [hAgree [hL [hBound _]]]]]]]]]:=
  @current_lipschitz_global_plateau_exists R n nu U hU K G hLocal.
have hFBound:@is_metric_lipschitz_bound R
    (inner_metric_space (@euclidean_inner_productP R n))
    (inner_metric_space (@euclidean_inner_productP R nu)) setT F L.
  split;first exact:ltW hL.
  move=>x y _ _;change (inner_norm (@euclidean_inner_productP R nu) (F x-F y)<=
    L*inner_norm (@euclidean_inner_productP R n) (x-y));exact:(@hBound x y).
have hLip:=metric_lipschitz_of_bound hFBound.
have hNull:=@current_rectifiable_undefined_image_null_global R h2 n nu m U hU K xi F hXi hLip.
have hDomain:=@current_rectifiable_image_density_conull_from_undefined_image R h2 n nu m
  W F xi (@current_rectifiable_locus_measurable R h2 n m U K xi hXi)
  (current_rectifiable_field_rectifiable hXi).2 hLip hNull.
have hEqual:=@current_rectifiable_image_density_maps_equal R h2 n nu m W F G xi
  (fun x hx=>@hAgree x (@hKN x (@current_rectifiable_locus_in_compact R h2 n m
    U K xi hXi x hx))).
by rewrite -hEqual.
Qed.
