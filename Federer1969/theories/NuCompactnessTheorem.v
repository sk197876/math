(** Federer (1969), 4.2.26, p. 432. The actual compact
    factor admits finite nets of bounded modular normal
    mass. The compactness conclusion also uses the integral
    class closure assertion on the same page. *)
From mathcomp Require Import all_boot all_order all_algebra quotient
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  HilbertFormCompactness SmoothCompactSet LipschitzNeighbourhoodRetractUP
  IntegralCurrentClassesUP IntegralCurrentGroupSpaces
  AdditiveSubgroupRepresentationUP
  FlatChainsModNuFactor FlatChainsModNuGroup FlatChainsModNuCongruence
  FlatChainsModNuNormalMass NuCompactnessNormalMass
  NuCompactnessDeformationWitness NuCompactnessTotalBounded.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuCompactnessTheorem.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n nu : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (@setT X).
Local Notation hFull :=
  (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Variable K : smooth_compact_set hNX Full.
Variable m : nat.
Local Notation G := (@integral_flat_current_group R h2 n m Full hFull K).
Local Notation inc :=
  (@integral_flat_current_inclusion R h2 n m Full hFull K).
Local Notation F := (@nu_flat_factor_group R h2 n Full hFull K nu m).
Local Notation IF :=
  (@is_integral_flat_current_supported_in R h2 n Full hFull m K).
Local Notation coset := (@nu_flat_coset R h2 n Full hFull K nu m).
Local Notation Nnu := (@nu_normal_mass R h2 n Full hFull nu m).
Local Notation Retract := (@is_metric_lipschitz_neighbourhood_retract
  R XT Full (smooth_compact_carrier K)).
Local Notation Intr := (@nu_integral_classes_in R h2 n Full hFull nu K m).
Local Notation A c := (@nu_compactness_integral_mass_set R h2 n nu K m c).
Local Notation Mass q := (@nu_chain_normal_mass R h2 n Full hFull nu m
  (@nu_flat_factor_inclusion R h2 n Full hFull nu K m q)).

(** Source for [nu_compactness_factor_normal_mass_sublevel]:
    p. 427 gives lower semicontinuity of modular mass, used
    on p. 432 together with the metric on p. 424 and the
    class inclusion and normal mass on pp. 425, 429. *)
Lemma nu_compactness_factor_normal_mass_sublevel (c : R) (p : F) :
  (forall e : R, 0 < e -> exists q : F,
    (Mass q <= c%:E)%E /\ mdist p q < e) -> (Mass p <= c%:E)%E.
Proof.
move=> hLimit; rewrite leNgt; apply/negP=> hGt.
pose z : G := repr p.
have eP : coset z = p by rewrite /nu_flat_coset pseudo_size_class_repr.
have hZ : IF (inc z) := additive_subgroup_representation_member
  (@integral_flat_current_group_laws R h2 n m Full hFull K) z.
rewrite -eP nu_compactness_normal_mass_coset in hGt.
have [e [he hLower]] := @nu_compactness_normal_mass_lower_semicontinuous
  R h2 n nu K m (inc z) c hZ hGt.
have [q [hqMass hqDist]] := hLimit e he.
pose w : G := repr q.
have eQ : coset w = q by rewrite /nu_flat_coset pseudo_size_class_repr.
have hW : IF (inc w) := additive_subgroup_representation_member
  (@integral_flat_current_group_laws R h2 n m Full hFull K) w.
rewrite -eQ nu_compactness_normal_mass_coset in hqMass.
have hDist := hqDist.
rewrite (metric_sym p q) -eP -eQ in hDist.
move: hDist; rewrite -lte_fin federer_4_2_26_factor_distance=> hClose.
have := hLower (inc w) hW hClose.
by rewrite ltNge hqMass.
Qed.

(** Source for [federer_4_2_26_integral_total_bounded]: the
    total boundedness in (4.2.17)^nu, Federer 4.2.26, p. 432,
    with the deformation premise proved at every mesh. *)
Theorem federer_4_2_26_integral_total_bounded (c : R) :
  (0 < nu)%N -> Retract -> 0 <= c ->
  forall eta : R, 0 < eta -> exists s : seq F,
    forall x, A c x -> exists y, y \in s /\ mdist x y < eta.
Proof.
move=> hNu hRet hc.
exact: (@nu_compactness_total_bounded R h2 n nu K m c hNu hRet
  (@nu_compactness_bounded_deformation_exists R h2 n nu K m hNu) hc).
Qed.

(** Source for [federer_4_2_26_integral_compactness]:
    (4.2.17)^nu, Federer 4.2.26, p. 432. Closure of the
    integral class for bounded normal mass follows from
    (4.2.16)^nu and is the remaining input. *)
Theorem federer_4_2_26_integral_compactness (c : R) :
  (0 < nu)%N -> Retract -> 0 <= c ->
  (forall p : F,
    (forall e : R, 0 < e -> exists q, A c q /\ mdist p q < e) -> Intr p) ->
  compact (A c).
Proof.
move=> hNu hRet hc hClass.
apply: (@federer_4_2_26_integral_compactness_from_closure
  R h2 n nu K m c hNu hRet
  (@nu_compactness_bounded_deformation_exists R h2 n nu K m hNu) hc).
move=> p hLimit; split; first exact: hClass p hLimit.
apply: nu_compactness_factor_normal_mass_sublevel=> e he.
have [q [[_ hq] hD]] := hLimit e he.
by exists q.
Qed.
End NuCompactnessTheorem.
