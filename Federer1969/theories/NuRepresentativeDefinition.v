(** Federer (1969), 4.2.26, p. 430. A representative modulo nu is a
    rectifiable current whose original variation is bounded by nu/2
    times Hausdorff measure on every subset of its domain. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct CurrentSpaces CurrentIntegrationCriterion
  IntegralCurrentClassesUP CurrentOpenAmbientVariationSealed
  CurrentOpenAmbientVariationLaws HausdorffMeasure MeasureUP MeasureBasic
  FatouNullRestriction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuRepresentativeDefinition.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space
  (inner_norm_real_norm (@euclidean_inner_productP R n))).
Local Notation IT := (inner_metric_space (@euclidean_inner_productP R n)).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Variables nu m : nat.
Local Notation C := (@current_space R h2 n U hU m).
Local Notation rect := (@is_rectifiable_current R h2 n U hU m).
Local Notation rep := (@is_integration_representable_current R h2 n m U hU).
Local Notation variation T hT :=
  (@CurrentOpenAmbientVariation.value R h2 n m U hU T hT).
Local Notation H := (@hausdorff_measure R IT m).
Local Notation c := ((nu%:R / 2 : R)%:E).

(** Source for [nu_representative]: the definition on p. 430 of
    Federer 4.2.26. The ambient variation vanishes outside U, so the
    bound on all ambient sets is equivalent to the printed bound. *)
Definition nu_representative (T : C) : Prop :=
  rect T /\ exists hT : rep T, forall A : set XT,
    (variation T hT A <= c * H A)%E.

(** Source for [nu_representative_bound]: the variation bound of
    Federer 4.2.26, p. 430, holds for any witness of representability,
    since it concerns the original variation of 4.1.7, p. 358. *)
Lemma nu_representative_bound (T : C) (hRep : nu_representative T)
    (hT : rep T) (A : set XT) : (variation T hT A <= c * H A)%E.
Proof.
have [_ [hT' hBound]] := hRep.
by rewrite (Prop_irrelevance hT hT').
Qed.

(** Source for [nu_representative_domain]: the printed bound on every
    subset of U in Federer 4.2.26, p. 430, is the ambient definition
    above by concentration of the variation on U. *)
Lemma nu_representative_domain (T : C) : nu_representative T <->
  rect T /\ exists hT : rep T, forall A : set XT, A `<=` U ->
    (variation T hT A <= c * H A)%E.
Proof.
split.
- move=> [hR [hT hBound]]; split=> //.
  by exists hT=> A _.
move=> [hR [hT hBound]]; split=> //; exists hT=> A.
have hCarried := @current_open_ambient_variation_outside_domain
  R h2 n m U hU T hT.
have hm := @current_open_ambient_variation_measure R h2 n m U hU T hT.
have hH := @hausdorff_measure_is_measure R IT m.
have hc : (0 <= c)%E by rewrite lee_fin divr_ge0 // ler0n.
rewrite -(@measure_conull_intersection_value R XT _ hm U A hCarried).
apply: (le_trans (hBound (A `&` U) (fun x hx => hx.2))).
have hSub : (A `&` U) `<=` A by move=> x hx; exact: hx.1.
have hMono := @measure_mono R IT H hH _ _ hSub.
exact: (lee_wpmul2l hc hMono).
Qed.
End NuRepresentativeDefinition.
