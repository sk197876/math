(** MK2, Lemma 3.9. The two position inequalities come from
    integrating the tangential and transverse velocity estimates. *)
From mathcomp Require Import all_boot all_order all_algebra reals lra.
From Federer Require Import TensorUP Hom RealNormUP NormDifferentialUP NormClassOneUP
  NormRegularity NormRegularityOperations NormHigherCurveDerivativeUP NormedCurveFundamentalTheorem
  NormedStieltjesUP NormedStieltjesLaws NormedStieltjesSums StieltjesSums StieltjesIntegral StieltjesMonotone
  ContinuousRealFunctional
  RealTrigonometryUP CircularTrigonometryUP CircularTrigonometrySealed
  CircularScalarLipschitz EllipticLegendreTrigonometry.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section BendingCurveIntegrals.
Variable R : realType.
Local Notation X := R^o.
Local Notation abs := (fun z : X => `|z|).
Local Notation hAbs := (scalar_absolute_value_norm R).
Local Notation c := (@CircularTrigonometry.cosine R).
Local Notation s := (@CircularTrigonometry.sine R).
Local Notation hb := (circular_trig_basic (@CircularTrigonometry.laws R)).
Local Notation id_integral N f a b z := (has_normed_stieltjes_integral N f (fun t => t) a b z).

(** Monotonicity of the tagged-sum integral for the two scalar
    comparisons in the proof of Lemma 3.9. *)
Lemma mk2_bending_scalar_integral_nonnegative (f : R -> X) (a b y : R) :
  id_integral abs f a b y -> (forall z, a <= z <= b -> 0 <= f z) -> 0 <= y.
Proof.
move=> [hab hInt] hF; apply/ler_addgt0Pr=> e he.
have [d [hd hLim]] := hInt e he.
have [k hk] := uniform_mesh_small hab hd.
pose w := uniform_partition a b k.
have hw := uniform_partition_is k hab.
have hLo := @stieltjes_sum_lower_bound R (fun t => t) (fun _ _ h => h) f 0 a b w hw hF.
rewrite mul0r in hLo.
have hClose := hLim w hw (uniform_partition_mesh (hk k (leqnn k))).
rewrite normed_stieltjes_sum_scalar ltr_norml in hClose.
move/andP: hClose=> [_ hBelow]; lra.
Qed.

Lemma mk2_bending_scalar_integral_compare (f q : R -> X) (a b x y : R) :
  id_integral abs f a b x -> id_integral abs q a b y ->
  (forall z, a <= z <= b -> q z <= f z) -> y <= x.
Proof.
move=> hf hq hBound; rewrite -subr_ge0.
apply: mk2_bending_scalar_integral_nonnegative (normed_stieltjes_integral_subtract hAbs hf hq) _.
by move=> z hz; rewrite subr_ge0; exact: hBound z hz.
Qed.

(** Bound the norm of the transverse displacement by the integral
    of the majorant. A norming functional reduces the vector
    comparison to the scalar comparison, as in Federer 2.4.12. *)
Lemma mk2_bending_vector_integral_compare (Y : lmodType R) (N : Y -> R)
    (hN : is_real_norm N) (f : R -> Y) (q : R -> X) (a b y : R) (x : Y) :
  id_integral N f a b x -> id_integral abs q a b y ->
  (forall z, a <= z <= b -> N (f z) <= q z) -> N x <= y.
Proof.
move=> hf hq hBound.
have [L [_ [hL hEq]]] := continuous_norming_real_functional hN x.
have hLinear : norm_bounded_linear N abs (hom_of_linear L).
  exists 1; split; first exact ler01.
  by move=> z; rewrite hom_of_linearE mul1r; exact: hL.
have hImage := normed_stieltjes_integral_linear_image hLinear hf.
rewrite -hEq -hom_of_linearE.
apply: mk2_bending_scalar_integral_compare hq hImage _=> z hz.
rewrite hom_of_linearE; exact: le_trans (ler_norm _) (le_trans (hL _) (hBound z hz)).
Qed.

(** The actual antiderivatives provide the sine and one-minus-cosine
    values in the position inequalities of Lemma 3.9. *)
Lemma mk2_bending_trigonometric_integrals (t : R) : 0 <= t ->
  id_integral abs c 0 t (s t) /\ id_integral abs s 0 t (1-c t).
Proof.
move=> ht.
have hCos := @normed_curve_fundamental_theorem R X abs hAbs (fun _ => True) s c 0 t ht
  (fun _ _ => Logic.I) (fun z _ => @circular_sine_full_differential R z)
  (norm_class_continuous (@circular_cosine_class_one R)).
rewrite (real_sine_zero hb) subr0 in hCos.
split; first exact hCos.
have hNegS : norm_class hAbs hAbs (fun _ => True) (fun z => -s z) 1%N.
  apply: (norm_class_domain_agreement _ (norm_class_scale (-1) (@circular_sine_class_one R)))=> z _.
  by rewrite scaleN1r.
have hNeg := @normed_curve_fundamental_theorem R X abs hAbs (fun _ => True) c (fun t => -s t) 0 t ht
  (fun _ _ => Logic.I) (fun z _ => @circular_cosine_full_differential R z)
  (norm_class_continuous hNegS).
have hPos := normed_stieltjes_integral_scale hAbs (-1) hNeg.
rewrite (real_cosine_zero hb) scaleN1r opprB in hPos.
apply: normed_stieltjes_integral_ext _ _ hPos=> z //.
by rewrite scaleN1r opprK.
Qed.

(** Integrate both velocity estimates along the original curve.
    The projected displacement is the integral of the projected
    actual velocity because both projections are bounded linear. *)
Lemma mk2_bending_integrate_velocity (Y : lmodType R) (N : Y -> R)
    (hN : is_real_norm N) (U : X -> Prop) (f v : X -> Y)
    (L : Hom Y X) (P : Hom Y Y) (t : R) :
  0 <= t -> f 0=0 -> norm_bounded_linear N abs L -> norm_bounded_linear N N P ->
  (forall z, 0 <= z <= t -> U z /\ c z <= L (v z) /\ N (P (v z)) <= s z) ->
  (forall z, U z -> has_norm_differential abs N U f z (scalar_coefficient_linear_map (v z))) ->
  norm_class_zero abs N U v -> s t <= L (f t) /\ N (P (f t)) <= 1-c t.
Proof.
move=> ht hZero hL hP hBounds hD hV.
have hVInt := @normed_curve_fundamental_theorem R Y N hN U f v 0 t ht
  (fun z hz => (hBounds z hz).1) hD hV.
rewrite hZero subr0 in hVInt.
have [hCos hSin] := mk2_bending_trigonometric_integrals ht.
split.
- have h := normed_stieltjes_integral_linear_image hL hVInt.
  apply: mk2_bending_scalar_integral_compare h hCos _=> z hz.
  exact: (hBounds z hz).2.1.
- have h := normed_stieltjes_integral_linear_image hP hVInt.
  apply: (@mk2_bending_vector_integral_compare Y N hN (fun z => P (v z)) s
    0 t (1-c t) (P (f t)) h hSin)=> z hz.
  exact: (hBounds z hz).2.2.
Qed.
End BendingCurveIntegrals.
