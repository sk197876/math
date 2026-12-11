(** Federer (1969), 4.1.32, p. 393: compare
    literal convex-cell coefficients in common affine
    coordinates. The original signed subset integral
    transforms by the absolute determinant, using the
    already proved linear coordinate law and translation
    invariance of 2.7.16, pp. 134–135. Both partial
    domains and both integral directions remain exact.
     *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import ExtendedRealOrderTopology
  Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric EuclideanLinearMaps EuclideanAdditiveGroup EuclideanLebesgueDimensions
  EuclideanLebesgueTranslation EuclideanLinearSubsetIntegral
  PartialFunctionUP PartialFunctionPrecomposition MeasureUP MeasurePushforward
  MeasureIntegralUP MeasureSubsetIntegral InjectiveSubsetIntegralTransport.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [euclidean_translation_subset_integral_iff]:
    translate the original subset and its original
    partial integrand together without changing the signed
    value, by 2.7.16, p. 135, supporting the
    original cell comparison of 4.1.32, p. 393.
    No finiteness or Borelness of the subset is added. *)
Theorem euclidean_translation_subset_integral_iff (R:realType) n
    (z:R_n R n) (W:set (R_n R n))
    (w:partial_function (R_n R n) (extended_real_line R)) a:
  is_measure_subset_integral (@euclidean_lebesgue_measure R n)
      ((fun x=>z+x) @` W) w a <->
    is_measure_subset_integral (@euclidean_lebesgue_measure R n) W
      (partial_function_precompose (fun x=>z+x) w) a.
Proof.
pose X:=R_n R n.
pose tau:=fun x:X=>z+x.
have hInj:injective tau:=can_inj (@euclidean_translationK R n z).
have hPush:measure_pushforward tau (@euclidean_lebesgue_measure R n)=
    @euclidean_lebesgue_measure R n.
  exact:(@euclidean_lebesgue_translation_pushforward R n z).
have hPre:tau @^-1` (tau @` W)=W.
  apply/seteqP;split=>x.
  - move=>[y hy he];have hyx:y=x by apply:hInj;exact:he.
    by rewrite -hyx.
  - move=>hx;by exists x.
have h:=@injective_image_subset_integral_iff R X X
  (@euclidean_lebesgue_measure R n) (@euclidean_lebesgue_measure R n)
  (@euclidean_lebesgue_is_measure R n) tau (tau @` W) w a hInj hPush.
by rewrite hPre in h.
Qed.

(** Source for [euclidean_affine_subset_integral_iff]:
    the original affine coordinate substitution has exactly
    the absolute determinant factor of its linear part,
    by 2.7.16, pp. 134–135, supporting 4.1.32,
    p. 393. The map is univalent; the source
    subset is merely Lebesgue measurable, and arbitrary
    signed infinite values and partial graphs are retained. *)
Theorem euclidean_affine_subset_integral_iff (R:realType) n
    (L:Hom (R_n R n) (R_n R n)) (z:R_n R n)
    (W:set (R_n R n))
    (w:partial_function (R_n R n) (extended_real_line R)) a:
  injective L->measure_measurable (@euclidean_lebesgue_measure R n) W->
  (is_measure_subset_integral (@euclidean_lebesgue_measure R n) W
      (partial_function_precompose (fun x=>z+L x) w) a <->
    is_measure_subset_integral (@euclidean_lebesgue_measure R n)
      ((fun x=>z+L x) @` W) w (`|euclidean_det (hom_as_linear L)|%:E*a)%E).
Proof.
move=>hInj hW.
pose tau:=fun x:R_n R n=>z+x.
have hImage:tau @` (L @` W)=(fun x=>z+L x) @` W.
  apply/seteqP;split.
  - move=>y [u [x hx <-] <-];by exists x.
  - move=>y [x hx <-];exists (L x);last reflexivity.
    by exists x.
have hLinear:=@euclidean_linear_subset_integral_iff R n (hom_as_linear L) W
  (partial_function_precompose tau w) a hInj hW.
have hTranslation:=@euclidean_translation_subset_integral_iff R n z (L @` W)
  w (`|euclidean_det (hom_as_linear L)|%:E*a)%E.
rewrite hImage in hTranslation.
change (is_measure_subset_integral (@euclidean_lebesgue_measure R n) W
    (partial_function_precompose (fun x=>z+L x) w) a <->
  is_measure_subset_integral (@euclidean_lebesgue_measure R n) (L @` W)
    (partial_function_precompose tau w) (`|euclidean_det (hom_as_linear L)|%:E*a)%E)
  in hLinear.
split=>h.
- exact:hTranslation.2 (hLinear.1 h).
- exact:hLinear.2 (hTranslation.1 h).
Qed.
