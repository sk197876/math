(** Federer (1969), 4.2.17, p. 415, and 4.2.26, p. 432.
    Finite cubical coefficient codes and a fixed retraction
    give total boundedness in the actual compact-factor metric. *)
From mathcomp Require Import all_boot all_order all_algebra quotient
  boolp classical_sets reals constructive_ereal topology ring.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  HilbertFormCompactness SmoothCompactSet LipschitzNeighbourhoodRetractUP
  CurrentSpaces IntegralCurrentClassesUP IntegralCurrentAlgebra
  IntegralCurrentGroupSpaces
  IntegralCurrentMonotone AdditiveSubgroupRepresentationUP
  FlatChainsModNuFactor FlatChainsModNuGroup FlatChainsModNuSize
  FlatChainsModNuCongruence FlatChainsModNuMass FlatChainsModNuNormalMass
  FlatCompactnessCauchy FlatCompactnessDeformation DeformationTheoremStatement
  NuDeformationCubicalFiniteCodes NuCompactnessCubicalCodes
  NuCompactnessRetraction NuCompactnessDeformationData NuCompactnessFiniteNets.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuCompactnessTotalBounded.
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
Local Notation Index := (smooth_compact_set hNX Full).
Local Notation car := smooth_compact_carrier.
Variable K : Index.
Variable m : nat.
Local Notation C := (@current_space R h2 n Full hFull m).
Local Notation G := (@integral_flat_current_group R h2 n m Full hFull K).
Local Notation inc :=
  (@integral_flat_current_inclusion R h2 n m Full hFull K).
Local Notation F := (@nu_flat_factor_group R h2 n Full hFull K nu m).
Local Notation Fnu J := (@nu_flat_size R h2 n Full hFull J nu m).
Local Notation IF J :=
  (@is_integral_flat_current_supported_in R h2 n Full hFull m J).
Local Notation Nnu := (@nu_normal_mass R h2 n Full hFull nu m).
Local Notation coset := (@nu_flat_coset R h2 n Full hFull K nu m).
Local Notation Cong := (@nu_congruent R h2 n Full hFull nu m).
Local Notation Retract :=
  (@is_metric_lipschitz_neighbourhood_retract R XT Full (car K)).
Local Notation gam := (@deformation_theorem_constant R n m).
Local Notation Def := (@nu_compactness_bounded_deformation R h2 n nu K m).

(** Source for [nu_compactness_integral_mass_set]: the set in
    (4.2.17)^nu, Federer 4.2.26, p. 432. Use the actual
    compact factor, with normal mass via the inclusion on p. 425. *)
Definition nu_compactness_integral_mass_set (c : R) : set F :=
  [set q | @nu_integral_classes_in R h2 n Full hFull nu K m q /\
    (@nu_chain_normal_mass R h2 n Full hFull nu m
      (@nu_flat_factor_inclusion R h2 n Full hFull nu K m q)
      <= c%:E)%E].

(** Source for [nu_compactness_normal_mass_coset]: p. 429
    defines the masses on the quotient and the diagram on p. 425
    identifies the image of the compact coset. *)
Lemma nu_compactness_normal_mass_coset (z : G) :
  @nu_chain_normal_mass R h2 n Full hFull nu m
    (@nu_flat_factor_inclusion R h2 n Full hFull nu K m (coset z))
  = Nnu (inc z).
Proof.
have [hInclude [hClass _]] :=
  @federer_4_2_26_diagram R h2 n Full hFull nu K m.
rewrite hClass.
have [_ hNorm] := @federer_4_2_26_chain_masses R h2 n Full hFull nu m
  (@nu_flat_inclusion_carrier R h2 n Full hFull K m z).
by rewrite hNorm hInclude.
Qed.

(** Source for [compact_pair_error]: the approximations in
    Federer 4.2.17, p. 415, compare two currents using their
    cubical terms. For the variant on p. 432, those terms
    can coincide modulo nu in a larger compact. *)
Local Lemma compact_pair_error (T U P Q : C) (b : R) :
  IF K (T - U) -> Cong P Q ->
  (exists J, (Fnu J (T - P) <= b%:E)%E) ->
  (exists J, (Fnu J (U - Q) <= b%:E)%E) ->
  exists E, IF E (T - U) /\ (Fnu E (T - U) <= (b + b)%:E)%E.
Proof.
move=> hTU [J hJ] [I hI] [H hH].
pose E := smooth_compact_union K
  (smooth_compact_union J (smooth_compact_union I H)).
have hKE : car K `<=` car E by move=> x hx; left.
have hJE : car J `<=` car E by move=> x hx; right; left.
have hIE : car I `<=` car E by move=> x hx; right; right; left.
have hHE : car H `<=` car E by move=> x hx; right; right; right.
exists E; split.
  exact: (@integral_flat_current_compact_monotone R h2 n Full hFull K E
    hKE m (T - U) hTU).
have hEP := le_trans
  (@nu_flat_size_mono R h2 n Full hFull nu I E m (T - P) hIE) hI.
have hEQ := le_trans
  (@nu_flat_size_mono R h2 n Full hFull nu H E m (U - Q) hHE) hH.
have hCut := @nu_flat_size_mono R h2 n Full hFull nu J E m (P - Q) hJE.
rewrite hJ in hCut.
have -> : T - U = (T - P) + (P - Q) + -(U - Q).
  by rewrite [T - P + _]addrA subrK opprB addrA subrK.
apply: le_trans (@nu_flat_size_add_any R h2 n Full hFull nu E m _ _) _.
rewrite nu_flat_size_opp EFinD.
apply: leeD _ hEQ.
apply: le_trans (@nu_flat_size_add_any R h2 n Full hFull nu E m _ _) _.
by rewrite -[b%:E]adde0; exact: leeD hEP hCut.
Qed.

(** Source for [nu_compactness_total_bounded]: Federer 4.2.26,
    p. 432, applies the finite cubical comparison of 4.2.17,
    p. 415, to the actual metric of F^nu_(m,K). The common
    compact for cubical terms at each mesh comes from the
    deformation premise. *)
Theorem nu_compactness_total_bounded (c : R) :
  (0 < nu)%N -> Retract -> Def -> 0 <= c ->
  forall eta : R, 0 < eta -> exists s : seq F,
    forall x, nu_compactness_integral_mass_set c x ->
      exists y, y \in s /\ mdist x y < eta.
Proof.
move=> hNu hRet hDef hc eta heta.
apply: nu_compactness_finite_net => u hu.
have [L [hL hComp]] := @nu_compactness_retraction_comparison R h2 n nu m K hRet.
have hg : 0 <= gam := @flat_compactness_constant_ge0 R n m.
pose B := L * (2 * (gam * c)).
have h2R : (0 : R) <= 2 by rewrite ler0n.
have hB : 0 <= B := mulr_ge0 (ltW hL) (mulr_ge0 h2R (mulr_ge0 hg hc)).
have hB1 : 0 < B + 1 := ltr_wpDl hB ltr01.
pose e := eta / (B + 1).
have he : 0 < e := divr_gt0 heta hB1.
have hSmall : L * ((gam * e * c) + (gam * e * c)) < eta.
  have -> : L * ((gam * e * c) + (gam * e * c)) = B * e.
    by rewrite /B; ring.
  rewrite /e mulrA (ltr_pdivrMr _ _ hB1) mulrDr mulr1.
  by rewrite [B * eta]mulrC ltrDl.
pose z i : G := repr (u i).
pose T i := inc (z i).
have hZ i : coset (z i) = u i by rewrite /nu_flat_coset pseudo_size_class_repr.
have hT i : IF K (T i) := additive_subgroup_representation_member
  (@integral_flat_current_group_laws R h2 n m Full hFull K) (z i).
have hNT i : (Nnu (T i) <= c%:E)%E.
  have hN := (hu i).2.
  by rewrite -hZ nu_compactness_normal_mass_coset in hN.
have [D hD] := nu_compactness_deformation_approximation c hDef he.
have [P hP] := choice (fun i : nat => hD (T i) (hT i) (hNT i)).
have [I [f hf]] := @nu_compactness_dilated_cubical_codes R h2 n nu e D m P
  hNu he (fun i => let: And5 A _ _ _ _ := hP i in A)
  (fun i => let: And5 _ A _ _ _ := hP i in A)
  (fun i => let: And5 _ _ A _ _ := hP i in A)
  (fun i => let: And5 _ _ _ A _ := hP i in A).
have [i hi] := nu_deformation_finite_code_tail_recurrent f.
have [j [hij ef]] := hi i (leqnn i) i.+1.
exists i, j; split=> //.
have hTU : IF K (T i - T j) :=
  integral_flat_current_subtract_supported (hT i) (hT j).
have [E [hE hBound]] := compact_pair_error hTU (hf i j (esym ef))
  (let: And5 _ _ _ _ A := hP i in A) (let: And5 _ _ _ _ A := hP j in A).
rewrite -lte_fin.
rewrite -!hZ (@federer_4_2_26_factor_distance R h2 n Full hFull K nu m).
apply: le_lt_trans (hComp E _ hTU hE) _.
have hL0 : (0 <= L%:E)%E by rewrite lee_fin ltW.
apply: le_lt_trans (lee_wpmul2l hL0 hBound) _.
by rewrite -EFinM lte_fin.
Qed.

(** Source for [federer_4_2_26_integral_compactness_from_closure]:
    (4.2.17)^nu in Federer 4.2.26, p. 432. The deformation
    supplies finite nets, the quotient is complete by p. 424,
    and the bounded integral family is closed by (4.2.16)^nu. *)
Theorem federer_4_2_26_integral_compactness_from_closure (c : R) :
  (0 < nu)%N -> Retract -> Def -> 0 <= c ->
  (forall p : F,
    (forall e : R, 0 < e -> exists a,
      nu_compactness_integral_mass_set c a /\ mdist p a < e) ->
    nu_compactness_integral_mass_set c p) ->
  compact (nu_compactness_integral_mass_set c).
Proof.
move=> hNu hRet hDef hc hClosed.
apply: nu_compactness_of_closed_finite_nets; first exact:
  (@federer_4_2_26_factor_complete R h2 n Full hFull K nu m).
  exact: hClosed.
exact: nu_compactness_total_bounded hNu hRet hDef hc.
Qed.
End NuCompactnessTotalBounded.
