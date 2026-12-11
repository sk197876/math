(** Federer (1969), 4.2.26, p. 431. The two modular closure
    assertions in the original metric factor at a compact
    Lipschitz neighbourhood retract. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct SmoothCompactSet LipschitzNeighbourhoodRetractUP
  CurrentSpaces CurrentBoundary IntegralCurrentClassesUP
  IntegralCurrentInclusions RectifiableCurrentBasic
  IntegralCurrentAlgebra IntegralCurrentGroupSpaces
  AdditiveSubgroupRepresentationUP
  FlatChainsModNuSize FlatChainsModNuGroup FlatChainsModNuBoundary
  FlatChainsModNuCongruence FlatChainsModNuInterior FlatChainsModNuRetract
  FlatChainsModNuMass
  FlatChainsModNuMassApprox FlatChainsModNuNormalMass FlatChainsModNuFactor
  NuClosureGlobal NuClosureRepresentativeIndex.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuClosureLocal.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n nu : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Variable K : smooth_compact_set hNX Full.
Hypothesis hNu : (0 < nu)%N.
Hypothesis hRet : @is_metric_lipschitz_neighbourhood_retract R XT Full
  (smooth_compact_carrier K).
Local Notation C m := (@current_space R h2 n Full hFull m).
Local Notation G m := (@integral_flat_current_group R h2 n m Full hFull K).
Local Notation F m := (@nu_flat_factor_group R h2 n Full hFull K nu m).
Local Notation inc m := (@integral_flat_current_inclusion R h2 n m Full hFull
  K).
Local Notation hG m := (@integral_flat_current_group_laws R h2 n m Full hFull
  K).
Local Notation bd j := (@current_boundary R h2 n j Full hFull).
Local Notation bdF j := (@nu_flat_factor_boundary R h2 n Full hFull K nu j).
Local Notation Mnu m := (@nu_mass R h2 n Full hFull nu m).
Local Notation coset m := (@nu_flat_coset R h2 n Full hFull K nu m).
Local Notation RClass m := (@nu_rect_classes_in R h2 n Full hFull nu K m).
Local Notation IClass m := (@nu_integral_classes_in R h2 n Full hFull nu K m).
Local Notation factorMass m p := (@nu_chain_mass R h2 n Full hFull nu m
  (@nu_flat_factor_inclusion R h2 n Full hFull nu K m p)).

(** Source for [nu_closure_factor_mass_coset]: M^nu on the
    local metric factor is the mass of its representative by
    the diagram of p. 425 and the congruence invariance of p. 427. *)
Lemma nu_closure_factor_mass_coset m (z : G m) :
  factorMass m (coset m z) = Mnu m (inc m z).
Proof.
have [hInclude [hClass _]] :=
  @federer_4_2_26_diagram R h2 n Full hFull nu K m.
rewrite hClass.
have [hMass _] := @federer_4_2_26_chain_masses R h2 n Full hFull nu m
  (@nu_flat_inclusion_carrier R h2 n Full hFull K m z).
by rewrite hMass hInclude.
Qed.

(** Source for [federer_4_2_26_closure_mass]: the finite mass
    equality (4.2.16)^nu of Federer 4.2.26, p. 431, in the
    original fixed-compact metric factor. *)
Theorem federer_4_2_26_closure_mass m (p : F m) :
  (factorMass m p < +oo)%E <-> RClass m p.
Proof.
split; last first.
  move=> [z [hz ->]].
  rewrite nu_closure_factor_mass_coset.
  have hM := @nu_mass_le_rect_mass R h2 n Full hFull nu K m (inc m z) hz.
  exact: le_lt_trans hM (rectifiable_current_finite_mass hz).
pose z : G m := repr p.
have eP : coset m z = p by rewrite /nu_flat_coset pseudo_size_class_repr.
rewrite -eP nu_closure_factor_mass_coset => hMass.
have hZ := additive_subgroup_representation_member (hG m) z.
have hZF : @is_integral_flat_current R h2 n Full hFull m (inc m z) by exists K.
have [Y [hY hZY]] := @federer_4_2_26_finite_mass_rectifiable R h2 n nu hNu m
  (inc m z) hZF hMass.
have hSup : @nu_support R h2 n Full hFull nu m (inc m z) `<=`
    smooth_compact_carrier K.
  move=> x hx; apply: (@nu_flat_support_in R h2 n Full hFull K m _ hZ).
  exact: (@federer_4_2_26_support_subset R h2 n Full hFull nu m _ hZF x hx).
have [S [hS [_ hZS]]] := @nu_closure_supported_representative R h2 n nu m K
  (inc m z) Y hNu hRet hZF hMass hSup hY hZY.
have hSFlat := rectifiable_current_is_integral_flat_supported hS.
have [w ew] := additive_subgroup_representation_full (hG m) hSFlat.
exists w; split; first by rewrite ew.
apply: (@federer_4_2_26_factor_coset_eq R h2 n Full hFull K nu m z w).2.
rewrite ew.
have [J hJ] := hZS.
apply: (@nu_flat_retract_null R h2 n Full hFull nu K J m (inc m z - S)
  hRet _ hJ).
exact: integral_flat_current_subtract_supported hZ hSFlat.
Qed.

(** Source for [federer_4_2_26_closure_boundary]: the
    rectifiable finite-boundary-mass equality (4.2.16)^nu,
    Federer 4.2.26, p. 431. *)
Theorem federer_4_2_26_closure_boundary j (p : F j.+1) :
  (RClass j.+1 p /\ (factorMass j (bdF j p) < +oo)%E) <-> IClass j.+1 p.
Proof.
change ((RClass j.+1 p /\ (factorMass j (bdF j p) < +oo)%E) <->
  RClass j.+1 p /\ RClass j (bdF j p)).
by rewrite -(federer_4_2_26_closure_mass (bdF j p)).
Qed.
End NuClosureLocal.
