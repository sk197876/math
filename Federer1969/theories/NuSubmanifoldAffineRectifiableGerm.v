(** Federer (1969), 4.1.18, p. 376, and 4.2.27, p. 432.
    An integral flat current carried locally by an affine
    plane of its degree has a rectifiable germ there. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  HilbertFormCompactness SmoothCompactSet SmoothTestSpaces
  CurrentSpaces CurrentMassSealed CurrentSupportGeometry CurrentSupportAgreement
  CurrentNeighbourhoodCutoff CurrentContraction CurrentContractionSupport
  CurrentTestContractionSupport CurrentScalarPlateau
  FlatCurrentSmoothContraction
  FlatCurrentsUP IntegralCurrentClassesUP IntegralCurrentInclusions
  IntegralCurrentUnionInclusions
  AffineSubspaceSpace AffinePlaneNonexpandingSection LipschitzUP LipschitzBasic
  CurrentFlatLipschitzPushforwardSealed CurrentFlatSupportSectionRecovery
  CurrentNormalLipschitzMassBound CurrentTopFlatDensity
  CompactSummableMultivectorDensity FlatChainLocalisation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuSubmanifoldAffineRectifiableGerm.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X d := (R_n R d).
Local Notation NX d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation hNX d :=
  (inner_norm_real_norm (@euclidean_inner_productP R d)).
Local Notation XT d := (real_norm_metric_space (hNX d)).
Local Notation Full d := (@setT (X d)).
Local Notation hFull d := (fun (x : X d) (_ : True) =>
  @norm_full_domain_interior R (X d) (NX d) x).
Local Notation C d := (@current_space R h2 d (Full d) (hFull d) m).
Local Notation Flat d := (@is_flat_current R h2 d m (Full d) (hFull d)).
Local Notation spt d := (@current_support R h2 d (Full d) (hFull d) m).
Local Notation M d := (@CurrentMass.value R h2 d m (Full d) (hFull d)).
Local Notation tspt p := (@current_test_support R h2 n p (Full n) (hFull n)).
Local Notation GIF := (@is_integral_flat_current R h2 n (Full n) (hFull n) m).
Local Notation Rect := (@is_rectifiable_current R h2 n (Full n) (hFull n) m).
Local Notation hE p := (@current_smooth_space_laws R h2 n (Full n) (hFull n) p).
Local Notation img a b f :=
  (fun (x : X a) (_ : True) => (Logic.I : Full b (f x))).
Local Notation Push a b f l :=
  (@CurrentFlatLipschitzPushforward.value R h2 a b m
    (Full a) (Full b) (hFull a) (hFull b) f (img a b (f%function)) l).

(** Source for [nu_submanifold_affine_rectifiable_germ]: use the
    small scalar cutoff in 4.1.12, p. 368, to get an ordinary
    flat plane current of finite mass by 4.1.18, p. 376. The
    germ is rectifiable by 4.2.27, p. 432. *)
Theorem nu_submanifold_affine_rectifiable_germ (T : C n) (a : X n)
    (W A : set (XT n)) :
  GIF T -> open W -> W a ->
  @is_affine_subspace_dim R (X n) m A -> spt n T `&` W `<=` A ->
  exists S : C n, Rect S /\ ~ spt n (T - S) a.
Proof.
move=> hTI hW ha hA hSup.
pose K := @smooth_compact_singleton R (X n) (NX n) (hNX n)
  (Full n) a I.
have hKW : smooth_compact_carrier K `<=` W.
  move=> x hx; have -> : x = a := hx.
  exact ha.
have [gamma [hGamma [V [hV [hKV [_ hOne]]]]]] :=
  @current_neighbourhood_scalar_cutoff R h2 n (Full n) (hFull n)
    K W hW hKW (subsetT _).
pose phi := smooth_test_inclusion (hE 0%N) gamma.
pose Y := @current_contraction R h2 n 0%N m (Full n) (hFull n) phi T.
have hNear : spt n (T - Y) `<=` (Full n `&` ~` V).
  apply: (@current_support_difference_agreement R h2 n m (Full n)
    (hFull n) T Y V hV) => psi hPsi.
  rewrite /Y current_contraction_evaluation.
  by rewrite (@current_scalar_test_local_plateau R h2 n m (Full n)
    (hFull n) V phi hOne psi hPsi).
have hYa : ~ spt n (T - Y) a.
  move=> hx; exact: ((hNear a hx).2 (hKV a erefl)).
have hYS : spt n Y `<=` A.
  move=> x hx; apply: hSup; split.
  - exact: (@current_contraction_support_subset R h2 n 0%N m (Full n)
      (hFull n) phi T x hx).
  exact: (hGamma x (@current_contraction_test_support_subset R h2 n 0%N m
    (Full n) (hFull n) gamma T x hx)).
have hYF : Flat n Y.
  have [J hJ] := integral_flat_current_is_flat hTI.
  exists J.
  exact: (@flat_current_smooth_contraction_supported R h2 n 0%N m
    (Full n) (hFull n) J phi T hJ).
have [f [g [_ [_ [hgf [hRange [hIso hNon]]]]]]] :=
  @affine_plane_nonexpanding_section_exists R n m A hA.
have hF : @is_metric_lipschitz_bound R (XT m) (XT n) (Full m) f 1.
  split; first exact: ler01.
  by move=> x y _ _; rewrite !real_norm_metric_distanceE mul1r hIso.
have hG : @is_metric_lipschitz_bound R (XT n) (XT m) (Full n) g 1.
  split; first exact: ler01.
  by move=> x y _ _; rewrite !real_norm_metric_distanceE mul1r hNon.
pose hf := metric_lipschitz_is_local (metric_lipschitz_of_bound hF).
pose hg := metric_lipschitz_is_local (metric_lipschitz_of_bound hG).
pose P := Push n m g hg Y hYF.
pose hPF : Flat m P := (@CurrentFlatLipschitzPushforward.laws R h2 n m m
  (Full n) (Full m) (hFull n) (hFull m) g (img n m g) hg Y hYF).1.
have [xi eP] := (@current_top_flat_density R h2 m (Full m) (hFull m) P).1 hPF.
have hMP : (M m P < +oo)%E.
  by rewrite eP compact_summable_multivector_current_mass ltry.
have eY : Push m n f hf P hPF = Y.
  apply: (@current_flat_support_section_recovery R h2 n m m
    (Full n) (Full m) (hFull n) (hFull m) g f (img n m g) (img m n f)
    hg hf Y hYF) => x hx.
  by have [y <-] := (hRange x).2 (hYS x hx); rewrite hgf.
have hMY : (M n Y < +oo)%E.
  have [J hJ] := hPF.
  have hImage := (@CurrentFlatLipschitzPushforward.laws R h2 m n m
    (Full m) (Full n) (hFull m) (hFull n) f (img m n f) hf P hPF).2 J hJ.
  have hBound := @current_flat_lipschitz_image_mass_bound R h2 m n m
    (Full m) (Full n) (hFull m) (hFull n) f (img m n f) hf J P
    (Push m n f hf P hPF) 1 hJ hMP hImage
    (metric_lipschitz_bound_restrict (subsetT _) hF).
  rewrite eY expr1n mul1e in hBound.
  exact: le_lt_trans hBound hMP.
apply: (@federer_4_2_27 R h2 n m T a hTI).
by exists Y.
Qed.
End NuSubmanifoldAffineRectifiableGerm.
