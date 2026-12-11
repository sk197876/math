(** Federer (1969), 4.1.28(3), p. 385:
    translating an unsigned compact parameter set and
    precomposing its map by the inverse translation
    leaves its actual image current unchanged. Use
    the original smooth translation law, 4.1.18,
    p. 374, and the flat composition law. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals topology.
From Federer Require Import FiniteCoordinates
  Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct EuclideanAdditiveGroup
  LipschitzUP LipschitzBasic MetricLipschitzComposition
  MetricLocalLipschitzComposition EuclideanLebesgueDimensions MeasureUP
  EuclideanCharacteristicCurrent ExteriorGrading FiniteExteriorPowers
  CurrentSpaces CurrentTranslations
  FlatCurrentsUP CurrentFlatLipschitzPushforwardSealed
  CurrentFlatLipschitzPushforwardBasic CurrentFlatLipschitzComposition
  CurrentFlatSmoothPushforward CurrentFlatLipschitzSupportAgreement
  EuclideanCharacteristicTranslation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [unsigned_source_translation_lipschitz]: the
    translations used in 4.1.28, p. 385,
    have the original global bound one, including
    the zero-dimensional source. *)
Lemma unsigned_source_translation_lipschitz (R : realType) m (z : R_n R m) :
  @is_metric_lipschitz R
    (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R m)))
    (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R m)))
    setT (@euclidean_translation R m z).
Proof.
exists 1; split; first exact: ltr01.
split; first exact: ler01.
move=> x y _ _.
change (is_true (inner_norm (@euclidean_inner_productP R m)
  ((z+x)-(z+y))<=1*inner_norm (@euclidean_inner_productP R m) (x-y))).
have hDifference : (z+x)-(z+y)=x-y.
  by rewrite opprD addrACA subrr add0r.
by rewrite hDifference mul1r.
Qed.

Section UnsignedSourceTranslation.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables m n : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R m)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation MX := (real_norm_metric_space hNX).
Local Notation MY := (real_norm_metric_space hNY).
Local Notation FullX := (fun _ : X => True).
Local Notation FullY := (fun _ : Y => True).
Local Notation hFullX := (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation hFullY := (fun (y : Y) (_ : True) => norm_full_domain_interior NY y).
Variable z : X.
Variable A : set X.
Hypothesis hA : measure_measurable (@euclidean_lebesgue_measure R m) A.
Local Notation tau := (@euclidean_translation R m z).
Local Notation back := (@euclidean_translation R m (-z)).
Local Notation B := (tau @` A).
Local Notation hB := (@characteristic_translation_image_measurable R m z A hA).
Local Notation CellA := (@euclidean_characteristic_current R h2 m A hA).
Local Notation CellB := (@euclidean_characteristic_current R h2 m B hB).
Hypothesis hFlat : @is_flat_current R h2 m m FullX hFullX CellA.
Let hTau := @unsigned_source_translation_lipschitz R m z.
Let hTauLocal := @metric_lipschitz_is_local R MX MX FullX tau hTau.

(** Source for [unsigned_source_translation_current]: the
    preceding actual smooth characteristic translation is
    the original flat image used for compact charts
    in 4.1.28, p. 385. The original source
    flatness is the only current premise. *)
Theorem unsigned_source_translation_current :
  @CurrentFlatLipschitzPushforward.value R h2 m m m
    FullX FullX hFullX hFullX tau (fun _ _ => Logic.I)
    hTauLocal CellA hFlat=CellB.
Proof.
have hSmooth := @current_flat_lipschitz_pushforward_smooth R h2 m m m
  FullX FullX hFullX hFullX tau (fun _ _ => Logic.I) hTauLocal
  CellA hFlat (@current_translation_smooth R m z)
  (@current_translation_proper R h2 m m z CellA).
have hTranslated := @characteristic_current_translation R h2 m m z A hA
  (e_lambda (@coordinate_basis R m) (ord_tuple m)).
exact: (eq_trans hSmooth hTranslated).
Qed.

Variable f : X -> Y.
Hypothesis hLip : @is_metric_lipschitz R MX MY FullX f.
Let F := fun x => f (back x).
Let hBack := @unsigned_source_translation_lipschitz R m (-z).
Let hF := @metric_lipschitz_whole_composite R MX MX MY back f hBack hLip.
Let hFLocal := @metric_lipschitz_is_local R MX MY FullX F hF.
Let hFOriginalLocal := @metric_lipschitz_is_local R MX MY FullX f hLip.

(** Source for [unsigned_source_translation_chart_image]:
    the same R^m source may be moved before
    finite gluing in 4.1.28, p. 385.
    Its inverse-translated map has exactly the same
    original image current. New source flatness is
    proved internally by the flat image laws. *)
Theorem unsigned_source_translation_chart_image :
  exists hFlatB : @is_flat_current R h2 m m FullX hFullX CellB,
    @CurrentFlatLipschitzPushforward.value R h2 m n m
      FullX FullY hFullX hFullY F (fun _ _ => Logic.I) hFLocal CellB hFlatB=
    @CurrentFlatLipschitzPushforward.value R h2 m n m
      FullX FullY hFullX hFullY f (fun _ _ => Logic.I)
      hFOriginalLocal CellA hFlat.
Proof.
pose Shift := @CurrentFlatLipschitzPushforward.value R h2 m m m
  FullX FullX hFullX hFullX tau (fun _ _ => Logic.I) hTauLocal CellA hFlat.
pose hShift := (@CurrentFlatLipschitzPushforward.laws R h2 m m m
  FullX FullX hFullX hFullX tau (fun _ _ => Logic.I) hTauLocal CellA hFlat).1.
have hTranslated : Shift=CellB := unsigned_source_translation_current.
have hFlatB : @is_flat_current R h2 m m FullX hFullX CellB.
  by rewrite -hTranslated.
pose hCompositeImage := fun (x : X) (_ : True) => (Logic.I:FullY (F (tau x))).
pose hCompositeLocal := @metric_local_lipschitz_composition R MX MX MY
  FullX FullX tau F (fun _ _ => Logic.I) hTauLocal hFLocal.
have hCompose := @current_flat_lipschitz_pushforward_composition R h2 m m n m
  FullX FullX FullY hFullX hFullX hFullY tau F
  (fun _ _ => Logic.I) (fun _ _ => Logic.I) hTauLocal hFLocal CellA hFlat.
have hReplace := @current_flat_lipschitz_pushforward_congruence R h2 m n m
  FullX FullY hFullX hFullY F (fun _ _ => Logic.I) hFLocal
  Shift CellB hShift hFlatB hTranslated.
have hAgreement : forall x, @current_support R h2 m FullX hFullX m CellA x ->
    F (tau x)=f x.
  move=> x _; by rewrite /F (@euclidean_translationK R m z x).
have hSame := @current_flat_lipschitz_support_agreement R h2 m n m
  FullX FullY hFullX hFullY (fun x => F (tau x)) f
  hCompositeImage (fun _ _ => Logic.I) hCompositeLocal hFOriginalLocal
  CellA hFlat hAgreement.
exists hFlatB.
exact: (eq_trans (esym hReplace) (eq_trans (esym hCompose) hSame)).
Qed.
End UnsignedSourceTranslation.
