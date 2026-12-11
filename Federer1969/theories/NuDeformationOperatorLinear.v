(** Federer (1969), 4.2.26, p. 431. Admissible deformation
    respects the integer multiples in a flat decomposition
    modulo nu. First obtain the scalar and addition law for
    the admissible normal currents in the decomposition. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct CurrentSpaces
  CurrentOpenRestriction CurrentMeasurableRestriction CurrentSlicesUP
  FlatCurrentsUP FlatCurrentUnion DeformationTheoremPolyhedral
  CurrentFlatLipschitzPushforwardSealed CurrentFlatLipschitzPushforwardBasic
  AdmissibleDeformationUP AdmissibleDeformationImage
  AdmissibleDeformationImageMass
  AdmissibleDeformationSuperlevel AdmissibleDeformationPushforward
  AdmissibleDeformationPushforwardValue AdmissibleDeformationChainImage
  AdmissibleDeformationChainValue AdmissibleDeformationLimit
  NuDeformationLimitLinear NuDeformationCutoffLinear.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuDeformationOperatorLinear.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n p m : nat.
Local Notation X := (R_n R n).
Local Notation Y := (R_n R p).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R p)).
Local Notation Full := (fun _ : X => True).
Local Notation FullY := (fun _ : Y => True).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation hFullY := (fun (y : Y) (_ : True) =>
  @norm_full_domain_interior R Y NY y).
Local Notation C := (@current_space R h2 n Full hFull m).
Variable u : X -> R.
Hypothesis hu : is_admissible_weight u.
Local Notation hc := (@admissible_weight_continuous R n u hu).
Local Notation W := (admissible_domain u).
Local Notation hW := (@admissible_domain_interior R n u hu).
Local Notation res := (@current_open_restriction R h2 n m W Full hW
  hFull (fun _ _ => Logic.I)).
Local Notation flatW := (@is_flat_current R h2 n m W hW).
Local Notation adm := (@is_admissible_degree_current R h2 n u m).
Local Notation Tr T hT r :=
  (@current_measurable_restriction R h2 n m Full hFull T hT.1.1.1
    (@current_slice_strict_superlevel R n Full u r)
    (@current_slice_strict_superlevel_measurable R h2 n Full hFull u hc
      m T hT.1.1.1 r)).
Variables f g : X -> Y.
Hypothesis hf : @is_admissible_function R n p u f.
Hypothesis hg : @is_admissible_function R n p u g.
Local Notation hLocal := (@admissible_function_local R n p u f hf).
Local Notation hImage := (fun (x : X) (_ : W x) => (I : FullY (f x))).
Local Notation img := (@admissible_image R h2 n p u hu f hf m).
Local Notation chn := (@admissible_chain_image R h2 n p u hu f g hf hg m).
Local Notation push T hT := (@admissible_degree_pushforward
  R h2 n p u hu f hf m T hT).
Local Notation chain T hT := (@admissible_degree_deformation_chain
  R h2 n p u hu f g hf hg m T hT).

(** Source for [nu_admissible_image_linear]: the ordinary image
    on a compact superlevel restriction is linear by 4.1.14,
    p. 371, as used for modular deformation in 4.2.26, p. 431. *)
Local Lemma nu_admissible_image_linear (c : R) (T S : C) :
  flatW (res T) -> flatW (res S) ->
  img (c *: T + S) = c *: img T + img S.
Proof.
move=> hT hS.
have e : res (c *: T + S) = c *: res T + res S by rewrite linearP.
pose hI := @flat_current_linear_combination R h2 n m W hW c
  (res T) (res S) hT hS.
have hTS : flatW (res (c *: T + S)) by rewrite e.
rewrite (@admissible_image_value R h2 n p u hu f hf m _ hTS)
  (@admissible_image_value R h2 n p u hu f hf m _ hT)
  (@admissible_image_value R h2 n p u hu f hf m _ hS).
rewrite (@current_flat_lipschitz_pushforward_congruence R h2 n p m
  W FullY hW hFullY f hImage hLocal _ _ hTS hI e).
exact: (@current_flat_lipschitz_pushforward_linear R h2 n p m W FullY
  hW hFullY f hImage hLocal c _ _ hT hS).
Qed.

(** Source for [nu_admissible_pushforward_linear]: the admissible
    pushforward in 4.2.2, p. 397 is linear on the normal currents
    used in the proof of 4.2.26, p. 431. *)
Lemma nu_admissible_pushforward_linear (c : R) (T S : C)
    (hT : adm T) (hS : adm S) (hTS : adm (c *: T + S)) :
  push (c *: T + S) hTS = c *: push T hT + push S hS.
Proof.
have [hL _ _] := @admissible_degree_pushforward_limit R h2 n p u hu f hf
  m (c *: T + S) hTS.
apply: (admissible_limit_unique hL).
have [hA _ _] := @admissible_degree_pushforward_limit R h2 n p u hu f hf
  m T hT.
have [hB _ _] := @admissible_degree_pushforward_limit R h2 n p u hu f hf
  m S hS.
have hC := @nu_admissible_limit_linear R h2 p m FullY hFullY _ _ _ _ c hA hB.
move=> e he; have [d [hd hD]] := hC e he.
exists d; split=> // r hr hrd.
rewrite (@nu_admissible_cutoff_linear R h2 n m u hu T S c r
  hT.1 hS.1 hT.1.1.1 hS.1.1.1 hTS.1.1.1).
rewrite (nu_admissible_image_linear c
  (@admissible_superlevel_image_flat R h2 n u hu m T hT r hr)
  (@admissible_superlevel_image_flat R h2 n u hu m S hS r hr)).
exact: hD.
Qed.

(** Source for [nu_admissible_chain_linear]: the admissible
    homotopy chain of 4.2.2, p. 397 is linear on the normal currents
    used in the proof of 4.2.26, p. 431. *)
Lemma nu_admissible_chain_linear (c : R) (T S : C)
    (hT : adm T) (hS : adm S) (hTS : adm (c *: T + S)) :
  chain (c *: T + S) hTS = c *: chain T hT + chain S hS.
Proof.
have [hL _ _] := @admissible_degree_deformation_chain_limit R h2 n p u hu
  f g hf hg m (c *: T + S) hTS.
apply: (admissible_limit_unique hL).
have [hA _ _] := @admissible_degree_deformation_chain_limit R h2 n p u hu
  f g hf hg m T hT.
have [hB _ _] := @admissible_degree_deformation_chain_limit R h2 n p u hu
  f g hf hg m S hS.
have hC := @nu_admissible_limit_linear R h2 p (1 + m)%N FullY hFullY
  _ _ _ _ c hA hB.
move=> e he; have [d [hd hD]] := hC e he.
exists d; split=> // r hr hrd.
rewrite (@nu_admissible_cutoff_linear R h2 n m u hu T S c r
  hT.1 hS.1 hT.1.1.1 hS.1.1.1 hTS.1.1.1).
rewrite (@deformation_chain_image_comb R h2 n p u hu f g hf hg
  m c _ _ (@admissible_superlevel_image_flat R h2 n u hu m T hT r hr)
  (@admissible_superlevel_image_flat R h2 n u hu m S hS r hr)).
exact: hD.
Qed.
End NuDeformationOperatorLinear.
