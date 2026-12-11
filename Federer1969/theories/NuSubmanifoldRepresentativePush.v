(** Federer (1969), 4.2.26, pp. 430 and 432. A sufficiently
    small bi-Lipschitz change of coordinates preserves a
    balanced rectifiable representative. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra ring.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  HilbertFormCompactness SmoothCompactSet CurrentSpaces FlatCurrentsUP
  IntegralCurrentClassesUP RectifiableCurrentPushforward
  CurrentLipschitzCompactImage CurrentFlatLipschitzPushforwardSealed
  LipschitzUP LipschitzBasic NormalTopCoefficient NuRepresentativeDefinition
  NuRepresentativeLipschitzVariation NuRepresentativeRounding.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuSubmanifoldRepresentativePush.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n nu m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (@setT X).
Local Notation hBase := (@normal_top_base_interior R n).
Variable hFull : forall x, Full x -> norm_domain_interior NX Full x.
Local Notation C := (@current_space R h2 n Full hFull m).
Local Notation Flat := (@is_flat_current R h2 n m Full hFull).
Local Notation Balanced := (@nu_representative R h2 n Full hFull nu m).
Variables f g : X -> X.
Hypothesis hf : @is_locally_metric_lipschitz R XT XT Full f.
Local Notation img := (fun (x : X) (_ : True) => (Logic.I : Full (f x))).
Local Notation Push := (@CurrentFlatLipschitzPushforward.value R h2 n n m
  Full Full hFull hFull f img hf).
Local Notation Lip f L := (@is_metric_lipschitz_bound R XT XT Full f L).

(** Source for [nu_submanifold_balanced_push]: use the variation
    estimate and integer rounding from the proof on p. 430 for the
    small changes of coordinates in the constancy result on p. 432. *)
Lemma nu_submanifold_balanced_push (T : C) (hTF : Flat T) (L : R) :
  (0 < nu)%N -> Balanced T -> 0 < L ->
  ((L ^+ m) ^+ 2) * (nu%:R / 2) < ((nu %/ 2).+1)%:R ->
  cancel f g -> cancel g f -> Lip f L -> Lip g L -> Balanced (Push T hTF).
Proof.
have eh : hFull = hBase := Prop_irrelevance _ _.
subst hFull.
move=> hNu hRep hL hGap hgf hfg hLipF hLipG.
pose Q := @CurrentFlatLipschitzPushforward.value R h2 n n m
  Full Full hBase hBase f img hf T hTF.
have hQR : @is_rectifiable_current R h2 n Full hBase m Q.
  have [K hK] := hRep.1.
  exists (@current_lipschitz_compact_image R n n Full Full
    hBase f img hf K).
  exact: rectifiable_current_lipschitz_pushforward hK.
have [hQ hVariation] :=
  @nu_representative_lipschitz_variation R h2 n m nu f g hf T hTF L
    hRep hL hgf hfg hLipF hLipG.
pose x := L ^+ m.
pose b := x * (nu%:R / 2) * x.
have hRound : b < ((nu %/ 2).+1)%:R.
  have -> : b = x ^+ 2 * (nu%:R / 2) by rewrite /b expr2; ring.
  exact hGap.
have hx : 0 <= x := exprn_ge0 _ (ltW hL).
have hc : (0 : R) <= nu%:R / 2 by rewrite divr_ge0 ?ler0n.
have hb : 0 <= b := mulr_ge0 (mulr_ge0 hx hc) hx.
exact: (@nu_representative_bound_round R h2 n m Full hBase nu Q hQ b
  hNu hQR hb hRound hVariation).
Qed.
End NuSubmanifoldRepresentativePush.
