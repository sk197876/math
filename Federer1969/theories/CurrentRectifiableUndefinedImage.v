(** Federer (1969), 4.1.30, p. 388:
    the undefined normalized summands have a null
    target image. Source approximate-differential exceptions
    are null by 3.2.19; the genuine
    zero-Jacobian image is null by 3.2.22.
    The unnormalised exterior coefficient retains critical
    points and is never divided by zero. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct ExteriorGrading SmoothCompactSet LipschitzUP LipschitzBasic
  PartialFunctionUP PartialFunctionBasic PartialFunctionSourceRestriction
  PartialFunctionExtensionUP MeasureUP MeasureAlmostUP MeasureAlmostBasic
  MeasureRestriction HausdorffMeasure HausdorffLipschitzImages
  MeasureApproximateDifferentialUP MeasureApproximateDifferentialUniqueness
  MeasureApproximateJacobianUP MeasureApproximateJacobian RectifiableApproximateJacobianValues
  NonnegativePartialRealExtension RectifiableZeroJacobianImage
  CurrentLipschitzGlobalPlateau CurrentRectifiableFieldUP CurrentRectifiableFieldLocus
  CurrentRectifiableImageCarrier CurrentRectifiableDifferentialImageUP
  CurrentRectifiableDifferentialImageSealed CurrentRectifiableDifferentialImageDomain
  CurrentRectifiableNormalisedImageUP CurrentRectifiableNormalisedImageSealed
  CurrentRectifiableCoefficientMapAgreement.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [current_rectifiable_undefined_in_locus]: undefined
    normalized coefficients can occur only on the
    original W in 4.1.30, p. 388.
    Every coefficient outside W is actually defined
    and zero, rather than given an auxiliary default. *)
Local Lemma current_rectifiable_undefined_in_locus (R:realType) n nu m
    (W:set (R_n R n)) (F:R_n R n->R_n R nu)
    (xi:R_n R n->exterior_power (R_n R n) m) x:
  ~partial_function_domain (@CurrentRectifiableNormalisedImage.value R n nu m W F xi) x->W x.
Proof.
move=>hUndefined;apply:contrapT=>hOutside;apply:hUndefined.
exists 0;apply:(@CurrentRectifiableNormalisedImage.laws R n nu m W F xi x 0).2.
left;by split.
Qed.

(** Source for [current_rectifiable_undefined_image_null_global]: the
    source-exception and genuine singular-image argument in
    4.1.30, p. 388, for the
    auxiliary global map. The original coefficient
    graph stays partial, and only the actual
    zero intrinsic Jacobian is excluded by coarea. *)
Theorem current_rectifiable_undefined_image_null_global (R:realType)
    (h2:(1+1:R)!=0) n nu m
    (U:set (R_n R n))
    (hU:forall x,U x->norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (K:smooth_compact_set (inner_norm_real_norm (@euclidean_inner_productP R n)) U)
    (xi:R_n R n->exterior_power (R_n R n) m)
    (F:R_n R n->R_n R nu):
  @is_current_rectifiable_field R h2 n m U K xi->
  @is_metric_lipschitz R
    (inner_metric_space (@euclidean_inner_productP R n))
    (inner_metric_space (@euclidean_inner_productP R nu)) setT F->
  @hausdorff_measure R (inner_metric_space (@euclidean_inner_productP R nu)) m
    (F @` (~` partial_function_domain (@CurrentRectifiableNormalisedImage.value
      R n nu m (current_rectifiable_field_locus xi) F xi)))=0.
Proof.
move=>hXi hLip.
pose X:=R_n R n.
pose Y:=R_n R nu.
pose W:=current_rectifiable_field_locus xi.
pose Z:=F @` W.
pose rho:=@hausdorff_measure R (inner_metric_space (@euclidean_inner_productP R n)) m.
pose gamma:=@hausdorff_measure R (inner_metric_space (@euclidean_inner_productP R nu)) m.
pose hRho:=@hausdorff_measure_is_measure R (inner_metric_space (@euclidean_inner_productP R n)) m.
pose hGamma:=@hausdorff_measure_is_measure R (inner_metric_space (@euclidean_inner_productP R nu)) m.
pose mu:=measure_restrict rho W.
pose g:=partial_function_source_restrict W (partial_function_total F).
pose jac:=measure_approximate_jacobian mu m m g.
pose a:=@CurrentRectifiableDifferentialImage.value R n nu m W F xi.
pose u:=@CurrentRectifiableNormalisedImage.value R n nu m W F xi.
have[L [hL hBound]]:=hLip.
have hFU:@is_metric_lipschitz R
    (inner_metric_space (@euclidean_inner_productP R n))
    (inner_metric_space (@euclidean_inner_productP R nu)) U F.
  exists L;split;first exact:hL.
  exact:(@metric_lipschitz_bound_restrict R
    (inner_metric_space (@euclidean_inner_productP R n))
    (inner_metric_space (@euclidean_inner_productP R nu)) setT U F L
    (fun _ _=>Logic.I) hBound).
have hLocal:=metric_lipschitz_is_local hFU.
have hMeasW:=@current_rectifiable_locus_measurable R h2 n m U K xi hXi.
have[hMeasZ hRectZ]:=@current_rectifiable_image_carrier R h2 n nu m U hU K xi F hXi hLocal.
have hAPoints:=@current_rectifiable_differential_image_conull_domain R h2 n nu m
  U hU K xi F hXi hLocal.
have hJacPoints:=@rectifiable_approximate_jacobian_values_almost R m n nu m W F
  (current_rectifiable_field_rectifiable hXi) hMeasW hLip.
pose P:set X:=partial_function_domain a `&` partial_function_domain jac.
have hGood:measure_almost_everywhere_on rho W P.
  apply:(measure_almost_everywhere_on_implication _ _ _).2.
  apply:(measure_almost_everywhere_mono hRho _ (measure_almost_everywhere_and hRho
    hAPoints ((measure_almost_everywhere_on_implication _ _ _).1 hJacPoints)))=>x [hA hJ] hWX.
  split;first exact:hA.
  have[j hj]:=hJ hWX;exists j;exact:(measure_approximate_jacobian_graph _ _ _ _ _ _).2 hj.
have hJPositive x j:partial_function_graph jac x j->0<=j.
  exact:measure_approximate_jacobian_nonnegative.
have[J [hPositive hJExt]]:=nonnegative_partial_real_extension hJPositive.
have hRange:forall x,W x->Z (F x).
  by move=>x hx;exists x.
have hCritical:gamma (F @` [set x|W x /\ J x=0])=0.
  exact:(@rectifiable_zero_intrinsic_jacobian_image_null R m n nu W Z F J
    (current_rectifiable_field_rectifiable hXi) hMeasW hRectZ hMeasZ hLip
    hRange hPositive hJExt).
have hBadNull:rho (W `\` P)=0:=hGood.
have hBadImage:gamma (F @` (W `\` P))=0.
  have hEstimate:=@hausdorff_lipschitz_image_bound R
    (inner_metric_space (@euclidean_inner_productP R n))
    (inner_metric_space (@euclidean_inner_productP R nu)) F L m hBound (W `\` P).
  rewrite /rho in hBadNull.
  rewrite hBadNull mule0 in hEstimate.
  apply/eqP; by rewrite /gamma eq_le hEstimate (measure_nonnegative hGamma).
have hCover:F @` (~` partial_function_domain u) `<=`
    (F @` (W `\` P)) `|` (F @` [set x|W x /\ J x=0]).
  move=>y [x hUndefined <-].
  have hWX:=@current_rectifiable_undefined_in_locus R n nu m W F xi x hUndefined.
  case:(pselect (P x))=>[[[z hA] [j hJac]]|hNotP];last first.
  - left;exists x;last reflexivity;by split.
  - have hJValue:J x=j:=hJExt x j hJac.
    case:(eqVneq j 0)=>[hZero|hNonzero].
    + right;exists x;last reflexivity;split;first exact:hWX.
      by rewrite hJValue hZero.
    + exfalso;apply:hUndefined.
      have[hOutside|[d [hLinear [hWX0 [hApprox hValue]]]]]:=
        (@CurrentRectifiableDifferentialImage.laws R n nu m W F xi x z).1 hA.
      * exfalso;exact:hOutside.1 hWX.
      * have[e [hE hNorm]]:=(measure_approximate_jacobian_graph _ _ _ _ _ _).1 hJac.
        have hSame:d=e:=measure_approximate_differential_unique hApprox hE.
        rewrite -hSame in hNorm.
        exists (j^-1*:z);apply:(@CurrentRectifiableNormalisedImage.laws R n nu m W F xi
          x (j^-1*:z)).2.
        right;exists d,hLinear,j,z;split;first exact:hWX.
        split;first exact:hApprox.
        split;first exact:hNorm.
        split;first exact:hNonzero.
        by split.
exact:(@measure_null_subset R Y gamma hGamma _ _ hCover
  (measure_null_union hGamma hBadImage hCritical)).
Qed.

(** Source for [current_rectifiable_undefined_image_null]: the
    exceptional-image conclusion for the original locally
    Lipschitz G in 4.1.30, p. 388.
    Agreement on the exact W transfers both
    the normalized partial graph and its bad
    image from the auxiliary global plateau. *)
Theorem current_rectifiable_undefined_image_null (R:realType)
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
  @hausdorff_measure R (inner_metric_space (@euclidean_inner_productP R nu)) m
    (G @` (~` partial_function_domain (@CurrentRectifiableNormalisedImage.value
      R n nu m (current_rectifiable_field_locus xi) G xi)))=0.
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
have hAgreeW:forall x,W x->F x=G x.
  move=>x hx;exact:(@hAgree x (@hKN x
    (@current_rectifiable_locus_in_compact R h2 n m U K xi hXi x hx))).
have hCoefficients:=@current_rectifiable_normalised_image_maps_equal R n nu m W F G xi hAgreeW.
have hNull:=@current_rectifiable_undefined_image_null_global R h2 n nu m U hU K xi F
  hXi (metric_lipschitz_of_bound hFBound).
have hImage:G @` (~` partial_function_domain
    (@CurrentRectifiableNormalisedImage.value R n nu m W G xi))=
    F @` (~` partial_function_domain
      (@CurrentRectifiableNormalisedImage.value R n nu m W F xi)).
  rewrite -hCoefficients;apply/seteqP;split.
  - move=>y [x hx <-];exists x;first exact:hx.
    exact:(@hAgreeW x (@current_rectifiable_undefined_in_locus R n nu m W F xi x hx)).
  - move=>y [x hx <-];exists x;first exact:hx.
    exact:esym (@hAgreeW x (@current_rectifiable_undefined_in_locus R n nu m W F xi x hx)).
by rewrite hImage.
Qed.
