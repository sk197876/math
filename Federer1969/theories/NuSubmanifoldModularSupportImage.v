(** Federer (1969), 4.1.14, p. 371, and 4.2.26, pp. 425, 432.
    Pushforward of the modular support and equality under a
    section on the original support. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import IntegralCurrentUnionInclusions
  GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  NormBoundedLinearTopology
  HilbertFormCompactness CurrentSpaces FlatCurrentsUP IntegralCurrentClassesUP
  IntegralCurrentInclusions CurrentFlatLipschitzPushforwardSealed
  CurrentFlatLipschitzPushforwardBasic CurrentFlatSupportSectionRecovery
  LipschitzUP MetricLocalLipschitzContinuity FlatChainsModNuCongruence
  FlatChainsModNuRepresentative NuBoundaryChartPush.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuSubmanifoldModularSupportImage.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables nu m : nat.
Local Notation X d := (R_n R d).
Local Notation NX d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation hNX d :=
  (inner_norm_real_norm (@euclidean_inner_productP R d)).
Local Notation XT d := (real_norm_metric_space (hNX d)).
Local Notation Full d := (@setT (X d)).
Local Notation hFull d := (fun (x : X d) (_ : True) =>
  @norm_full_domain_interior R (X d) (NX d) x).
Local Notation C d := (@current_space R h2 d (Full d) (hFull d) m).
Local Notation GIF d :=
  (@is_integral_flat_current R h2 d (Full d) (hFull d) m).
Local Notation Flat d := (@is_flat_current R h2 d m (Full d) (hFull d)).
Local Notation spt d := (@current_support R h2 d (Full d) (hFull d) m).
Local Notation sptNu d := (@nu_support R h2 d (Full d) (hFull d) nu m).
Local Notation image a b f :=
  (fun (x : X a) (_ : True) => (Logic.I : Full b (f x))).
Local Notation Push a b f hf :=
  (@CurrentFlatLipschitzPushforward.value R h2 a b m
    (Full a) (Full b) (hFull a) (hFull b) f (image a b (f%function)) hf).

(** Source for [nu_submanifold_modular_support_image]: use a
    representative in the open preimage of the complement of
    the excluded point, Federer 4.2.26, p. 425, and apply the
    ordinary support inclusion in 4.1.14, p. 371. *)
Lemma nu_submanifold_modular_support_image n p (f : X n -> X p)
    (hf : @is_locally_metric_lipschitz R (XT n) (XT p) (Full n) f)
    (T : C n) (hTF : Flat n T) :
  GIF n T -> sptNu p (Push n p f hf T hTF) `<=` f @` sptNu n T.
Proof.
move=> hTI y hy; apply: contrapT => hOut.
pose V : set (XT n) := f @^-1` (~` [set y]).
have hOpen : open V.
  apply: ((@continuousP (XT n) (XT p) f).1
    (@metric_local_lipschitz_continuous_whole R (XT n) (XT p) f hf)).
  apply: closed_openC.
  exact: (compact_closed (@metric_hausdorff R (XT p))
    (@compact_set1 (XT p) y)).
have hInside x (hx : sptNu n T x) : norm_domain_interior (NX n) V x.
  apply: (norm_domain_interior_neighbourhood (hNX n) V x).2.
  apply: hOpen => e.
  by apply: hOut; exists x.
have [S [hSI [hTS hSup]]] :=
  @federer_4_2_26_neighbourhood_representative R h2 n (Full n) (hFull n)
    nu m T V hTI hInside.
have hSF := integral_flat_current_is_flat hSI.
have hPushI := @nu_boundary_chart_push_integral_flat R h2 n p f hf
  m S hSF hSI.
have hPushC := @nu_boundary_chart_push_congruent R h2 n p nu f hf m
  T S hTF hSF hTI hSI hTS.
have hY := hy _ hPushI (nu_congruent_sym hPushC).
have [x hX e] := @current_flat_lipschitz_pushforward_support
  R h2 n p m (Full n) (Full p) (hFull n) (hFull p)
  f (image n p f) hf S hSF y hY.
exact: (hSup x hX e).
Qed.

(** Source for [nu_submanifold_modular_support_section]: the
    two p. 425 support inclusions for the chart map and its
    section give exact agreement on a supported plane, as
    required when applying the p. 432 constancy in coordinates. *)
Lemma nu_submanifold_modular_support_section n p (f : X n -> X p)
    (g : X p -> X n)
    (hf : @is_locally_metric_lipschitz R (XT n) (XT p) (Full n) f)
    (hg : @is_locally_metric_lipschitz R (XT p) (XT n) (Full p) g)
    (T : C n) (hTF : Flat n T) :
  GIF n T -> (forall x, spt n T x -> g (f x) = x) ->
  sptNu p (Push n p f hf T hTF) = f @` sptNu n T.
Proof.
move=> hTI hSection.
pose S := Push n p f hf T hTF.
pose hSF : Flat p S := (@CurrentFlatLipschitzPushforward.laws R h2 n p m
  (Full n) (Full p) (hFull n) (hFull p) f (image n p f) hf T hTF).1.
have hSI := @nu_boundary_chart_push_integral_flat R h2 n p f hf
  m T hTF hTI.
have hImage := @nu_submanifold_modular_support_image n p f hf T hTF hTI.
have hBack := @nu_submanifold_modular_support_image p n g hg S hSF hSI.
have eS : Push p n g hg S hSF = T :=
  @current_flat_support_section_recovery R h2 n p m
    (Full n) (Full p) (hFull n) (hFull p) f g (image n p f) (image p n g)
    hf hg T hTF hSection.
rewrite eS in hBack.
apply/seteqP; split; first exact hImage.
move=> y [x hX <-].
have [z hZ eZ] := hBack x hX.
have [w hW eW] := hImage z hZ.
have hSupp := @federer_4_2_26_support_subset R h2 n (Full n) (hFull n)
  nu m T hTI w hW.
have ew := hSection w hSupp.
have e : w = x by rewrite -ew eW eZ.
by rewrite -e eW.
Qed.
End NuSubmanifoldModularSupportImage.
