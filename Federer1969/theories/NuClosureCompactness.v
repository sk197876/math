(** Federer (1969), 4.2.26, p. 432. The compactness
    theorem in the actual fixed-compact metric factor. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct SmoothCompactSet LipschitzNeighbourhoodRetractUP
  IntegralCurrentGroupSpaces AdditiveSubgroupRepresentationUP
  FlatChainsModNuFactor FlatChainsModNuGroup FlatChainsModNuBoundary
  FlatChainsModNuCongruence FlatChainsModNuMass FlatChainsModNuNormalMass
  NuCompactnessTotalBounded NuCompactnessTheorem NuClosureLocal.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuClosureCompactness.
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
Local Notation G m := (@integral_flat_current_group R h2 n m Full hFull K).
Local Notation F m := (@nu_flat_factor_group R h2 n Full hFull K nu m).
Local Notation bdF j := (@nu_flat_factor_boundary R h2 n Full hFull K nu j).
Local Notation Mnu m := (@nu_mass R h2 n Full hFull nu m).
Local Notation coset m := (@nu_flat_coset R h2 n Full hFull K nu m).
Local Notation IClass m := (@nu_integral_classes_in R h2 n Full hFull nu K m).
Local Notation massF m p := (@nu_chain_mass R h2 n Full hFull nu m
  (@nu_flat_factor_inclusion R h2 n Full hFull nu K m p)).
Local Notation normF m p := (@nu_chain_normal_mass R h2 n Full hFull nu m
  (@nu_flat_factor_inclusion R h2 n Full hFull nu K m p)).

(** Source for [nu_closure_factor_normal_mass_components]: the
    local factor version of N^nu = M^nu + M^nu boundary from p. 429,
    used in the compactness assertion of p. 432. *)
Lemma nu_closure_factor_normal_mass_components j (p : F j.+1) :
  normF j.+1 p = (massF j.+1 p + massF j (bdF j p))%E.
Proof.
pose z : G j.+1 := repr p.
have e : coset j.+1 z = p by rewrite /nu_flat_coset pseudo_size_class_repr.
rewrite -e nu_compactness_normal_mass_coset.
rewrite ((@federer_4_2_26_boundary_homomorphism R h2 n Full hFull K nu j).1 z).
rewrite !nu_closure_factor_mass_coset nu_flat_boundary_carrierE.
by [].
Qed.

(** Source for [nu_closure_factor_finite_normal_mass_integral]:
    finite normal mass in the compact factor implies integral class
    membership by both equalities in (4.2.16)^nu, p. 431. *)
Lemma nu_closure_factor_finite_normal_mass_integral m (p : F m) :
  (normF m p < +oo)%E -> IClass m p.
Proof.
case: m p => [|j] p.
- pose z : G 0%N := repr p.
  have e : coset 0%N z = p by rewrite /nu_flat_coset pseudo_size_class_repr.
  rewrite -e nu_compactness_normal_mass_coset /= => hMass.
  apply: (@federer_4_2_26_closure_mass R h2 n nu K hNu hRet 0%N (coset 0%N
  z)).1.
  by rewrite nu_closure_factor_mass_coset.
rewrite nu_closure_factor_normal_mass_components => hN.
apply: (@federer_4_2_26_closure_boundary R h2 n nu K hNu hRet j p).1.
have hNonneg d (q : F d) : (0 <= massF d q)%E.
  pose z : G d := repr q.
  have e : coset d z = q by rewrite /nu_flat_coset pseudo_size_class_repr.
  by rewrite -e nu_closure_factor_mass_coset nu_mass_ge0.
split.
- apply: (@federer_4_2_26_closure_mass R h2 n nu K hNu hRet j.+1 p).1.
  exact: le_lt_trans (leeDl _ (hNonneg j (bdF j p))) hN.
exact: le_lt_trans (leeDr _ (hNonneg j.+1 p)) hN.
Qed.

(** Source for [federer_4_2_26_integral_compactness_unconditional]:
    (4.2.17)^nu, Federer 4.2.26, p. 432. The bounded integral
    family stays in the integral class by (4.2.16)^nu. *)
Theorem federer_4_2_26_integral_compactness_unconditional m (c : R) :
  0 <= c -> compact (@nu_compactness_integral_mass_set R h2 n nu K m c).
Proof.
move=> hc.
apply: (@federer_4_2_26_integral_compactness R h2 n nu K m c hNu hRet hc).
move=> p hLimit; apply: nu_closure_factor_finite_normal_mass_integral.
apply: le_lt_trans _ (ltry c).
apply: (@nu_compactness_factor_normal_mass_sublevel R h2 n nu K m c p).
move=> e he; have [q [[_ hq] hD]] := hLimit e he.
by exists q.
Qed.
End NuClosureCompactness.
