(** Federer (1969), 4.3.20, p. 461. The smooth tests along
    g_z and translation by -z have the original pullback
    coefficients and the original compact-test action. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals topology.
From Federer Require Import Hom TensorUP RealNormUP NormMetric NormDifferentialUP
  NormRegularity NormClassZeroTopology NormOpenDomainLaws InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct EuclideanBlockCoordinates EuclideanBlockLinearMaps
  EuclideanAdditiveGroup AlternatingForms AlternatingDual AlternatingPairing ExteriorMapScaling
  SmoothTestSpaces CurrentSpaces CurrentEuclideanLinearSmooth
  SmoothFormPullbackUP SmoothFormPullbackSealed CurrentPushforwardSealed
  CurrentProperSupport CurrentSplitMapProperSupport CurrentTranslations CurrentWholeProperPullbackTest
  CurrentIntersectionMaps CurrentIntersectionSmoothFibreMaps.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentIntersectionSmoothPullback.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Local Notation X i := (R_n R i).
Local Notation N i := (inner_norm (@euclidean_inner_productP R i)).
Local Notation hN i := (inner_norm_real_norm (@euclidean_inner_productP R i)).
Local Notation XT i := (real_norm_metric_space (hN i)).
Local Notation U i := (@setT (X i)).
Local Notation hU i := (fun x : X i => fun _ : True =>
  @norm_full_domain_interior R (X i) (N i) x).
Local Notation Range i := (fun (_ : X i) (_ : True) => (Logic.I : True)).
Local Notation C i d := (@current_space R h2 i (U i) (hU i) d).
Local Notation E i d := (@current_smooth_space R h2 i (U i) (hU i) d).
Local Notation EV i d := (@current_smooth_value R h2 i (U i) (hU i) d).
Local Notation DT i d := (@current_test_space R h2 i (U i) (hU i) d).
Local Notation TV i d := (@current_test_value R h2 i (U i) (hU i) d).
Local Notation Ev i d := (@current_value R h2 i (U i) (hU i) d).
Local Notation inc i d := (smooth_test_inclusion (@current_smooth_space_laws R h2 i (U i) (hU i) d)).
Local Notation Pull i j d f hf := (@SmoothFormPullback.operator R h2 i j d (U i) (U j)
  (hU i) (hU j) f (Range i) hf).
Local Notation CL i j L := (@current_euclidean_linear_smooth R i j L (U i) (hU i)).

(** Source for [current_intersection_linear_pullback_values]:
    the coefficient pullbacks of the linear maps in Federer
    4.3.20, p. 461, use the pullback of 4.1.6, p. 354. *)
Lemma current_intersection_linear_pullback_values i j d (L : Hom (X i) (X j))
    (omega : E j d) x :
  EV i d (Pull i j d L (CL i j L) omega) x = A_m_dual (hom_as_linear L) (EV j d omega (L x)).
Proof.
exact: (@smooth_form_pullback_values R i j d (U i) (U j) (E j d) (E i d) (EV j d) (EV i d)
  L (Pull i j d L (CL i j L)) (@SmoothFormPullback.laws R h2 i j d (U i) (U j)
    (hU i) (hU j) L (Range i) (CL i j L)) omega x L Logic.I
  (@current_euclidean_linear_differential R i j L (U i) (hU i) x Logic.I)).
Qed.

Variable n : nat.
Local Notation M := (n+n)%N.
Local Notation p := (@euclidean_first_block_map R n n).
Local Notation g := (@current_intersection_diagonal R n).
Local Notation gz := (@current_intersection_shifted_diagonal R n).
Local Notation hgz z := (@current_intersection_shifted_diagonal_smooth R n z).
Local Notation tau z := (@euclidean_translation R n (-z)).
Local Notation htau z := (@current_translation_smooth R n (-z)).

(** Source for [current_intersection_translated_form]: the
    coefficient field composed with translation by -z in Federer
    4.3.20, p. 461, as a form pulled back by this translation. *)
Definition current_intersection_translated_form d z : Hom (E n d) (E n d) :=
  Pull n n d (tau z) (htau z).

Lemma current_intersection_translated_form_values d (z : X n) (psi : E n d) x :
  EV n d (@current_intersection_translated_form d z psi) x = EV n d psi (x-z).
Proof.
have h := @current_translation_pullback_values R h2 n d (-z) psi x.
rewrite /euclidean_translation addrC in h.
exact h.
Qed.

(** Source for [current_intersection_shifted_support_proper]:
    the image g_z in Federer 4.3.20, p. 461, is proper on any
    current support by its continuous first projection. *)
Lemma current_intersection_shifted_support_proper z d (A : C n d) :
  @is_current_proper_on_support R h2 n M d (U n) (hU n) (U M) A (gz z) (Range n).
Proof.
apply: (@current_split_map_proper_on_support R h2 n M d (U n) (U M) (hU n) A
  (gz z) p (Range n) (Range M))=> [x _| |].
- change ((euclidean_block_split (euclidean_block_join (x,x-z))).1 = x).
  by rewrite euclidean_block_joinK.
- move=> x; exact: (@norm_class_zero_continuous_at R (X n) (X M) (N n) (N M) (hN n) (hN M)
    (U n) (gz z) x (norm_class_continuous (hgz z 0%N)) Logic.I).
- exact: (norm_class_continuous (CL M n p 0%N)).
Qed.

(** Source for [current_intersection_shifted_image]: the
    actual g_z pushforward in the slice formula of Federer
    4.3.20, p. 461, with the original proper image of 4.1.7, p. 359. *)
Definition current_intersection_shifted_image d z (A : C n d) : C M d :=
  @CurrentPushforward.value R h2 n M d (U n) (U M) (hU n) (hU M) A (gz z)
    (Range n) (hgz z) (@current_intersection_shifted_support_proper z d A).

(** Source for [current_intersection_shifted_image_test]: the
    action of g_z on a compact test used in Federer 4.3.20,
    p. 461, by the original pushforward pairing in 4.1.7, p. 359. *)
Lemma current_intersection_shifted_image_test d z (rho : DT M d) :
  exists sigma : DT n d,
    (forall x, TV n d sigma x = A_m_dual (hom_as_linear g) (TV M d rho (gz z x))) /\
    (forall A : C n d, Ev M d (current_intersection_shifted_image z A) rho = Ev n d A sigma).
Proof.
have [sigma hSigma] := @current_whole_proper_pullback_test R h2 n M d (gz z) (hgz z) rho
  (@current_intersection_shifted_diagonal_proper R n z).
exists sigma; split.
- move=> x.
  change (EV n d (inc n d sigma) x = A_m_dual (hom_as_linear g) (TV M d rho (gz z x))).
  rewrite hSigma.
  exact: (@smooth_form_pullback_values R n M d (U n) (U M) (E M d) (E n d) (EV M d) (EV n d)
    (gz z) (Pull n M d (gz z) (hgz z)) (@SmoothFormPullback.laws R h2 n M d (U n) (U M)
      (hU n) (hU M) (gz z) (Range n) (hgz z)) (inc M d rho) x g Logic.I
    (@current_intersection_shifted_diagonal_differential R n z x)).
- move=> A; exact: (@current_whole_pullback_action R h2 n M d (gz z) (hgz z) A rho sigma
    (@current_intersection_shifted_support_proper z d A) hSigma).
Qed.
End CurrentIntersectionSmoothPullback.
