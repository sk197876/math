(** Federer (1969), 4.2.9 DEFORMATION THEOREM, pp. 406-408: assembly.

    "Since the general theorem is easily reduced to the special case
    eps = 1 by means of the map mu_eps, we assume that eps = 1" (p. 406).
    For T in N_m(R^n) and eps > 0 put T' = mu_(1/eps)# T; choose a in A
    for T' as on pp. 406 and 408 (DeformationTheoremTranslation.v),
    form P', Q', S' at eps = 1 (DeformationTheoremDecomposition.v), and
    put P = mu_eps# P', Q = mu_eps# Q', S = mu_eps# S'.  The conclusions
    at eps = 1 (DeformationTheoremMass.v, DeformationTheoremSupport.v,
    DeformationTheoremClasses.v) transfer by DeformationTheoremDilation.v.
    The remaining cases are trivial: for m > n every current in
    D_m(R^n) vanishes (4.1.10, p. 364), so P = Q = S = 0; for
    m = n = 0 one takes P = T, Q = S = 0, since W'_0 = R^0.

    Endpoints:
    - [federer_4_2_9_main]: conclusions (1)-(7) (all except (8), (9)),
      without further hypotheses.
    - [federer_4_2_9_of_polyhedral_chains]: the full statement of
      DeformationTheoremStatement.v under
      [deformation_polyhedral_chain_hypothesis] (DeformationTheoremMain.v),
      the step of the proof of (8) and (9) on p. 407 that is not
      formalised. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct SmoothCompactSet TopologicalGroupUP CurrentSpaces
  CurrentBoundary CurrentIntegrationCriterion CurrentMassSealed
  CurrentMassBasic CurrentMassFiniteAlgebra CurrentSupportGeometry
  CurrentAboveDimension NormalCurrentsUP NormalCurrentLinear
  NormalCurrentBoundary IntegralCurrentClassesUP IntegralCurrentUnionGroups
  PolyhedralCurrentAlgebra PolyhedralCurrentUnion MeasureUP MeasureBasic
  MeasureAlmostBasic EuclideanLebesgueDimensions EuclideanClosedSupportTube
  CubicalSkeleton CubicalRetraction CubicalRetractionSymmetry CurrentDilation
  AdmissibleDeformationUP DeformationTheoremWeight
  DeformationTheoremAdmissible DeformationTheoremStatement
  DeformationTheoremDecomposition DeformationTheoremMass
  DeformationTheoremSupport DeformationTheoremCube DeformationTheoremClasses
  DeformationTheoremTranslation DeformationTheoremDilation
  DeformationTheoremMain.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section DeformationTheorem.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation C p := (@current_space R h2 n Full hFull p).
Local Notation M p T := (@CurrentMass.value R h2 n p Full hFull T).
Local Notation bd j T := (@current_boundary R h2 n j Full hFull T).
Local Notation spt p T := (@current_support R h2 n Full hFull p T).
Local Notation rep p T :=
  (@is_integration_representable_current R h2 n p Full hFull T).
Local Notation normal p T := (@is_normal_current R h2 n Full hFull p T).
Local Notation rect p T := (@is_rectifiable_current R h2 n Full hFull p T).
Local Notation integral p T := (@is_integral_current R h2 n Full hFull p T).
Local Notation polyhedral p T :=
  (@is_polyhedral_current R h2 n p Full hFull T).
Local Notation integral_polyhedral p T :=
  (@is_integral_polyhedral_current R h2 n p Full hFull T).
Local Notation tube := (@euclidean_closed_support_tube R n).
Local Notation gamma := (deformation_theorem_constant R n).
Local Notation Leb := (@euclidean_lebesgue_measure R n).

(** Source for [deformation_zero_current_support]: spt 0 is empty
    (4.1.7, p. 356); supporting lemma for the trivial cases of Federer
    4.2.9, p. 406. *)
Lemma deformation_zero_current_support p x : ~ spt p (0 : C p) x.
Proof.
move=> hx.
by have := current_support_zero_subset (smooth_compact_empty hNX Full) hx.
Qed.

(** Source for [deformation_integral_zero_current]: 0 is in I_m(R^n)
    (4.1.24, p. 381); supporting lemma for the trivial cases of Federer
    4.2.9, p. 406. *)
Lemma deformation_integral_zero_current p : integral p (0 : C p).
Proof.
exact: subgroup_unit (@integral_current_union_subgroup R h2 n p Full hFull).
Qed.

(** Source for [deformation_gamma_ge0]: gamma = 2 n^(2m+2) >= 0, Federer
    4.2.9, p. 406; supporting lemma for the trivial cases. *)
Lemma deformation_gamma_ge0 m : 0 <= gamma m.
Proof. by rewrite /deformation_theorem_constant mulr_ge0 ?exprn_ge0. Qed.

(** Source for [deformation_rescaled_support]: if
    spt B c {x : dist(x, spt mu_(1/eps)# A) <= r}, then
    spt mu_eps# B c {x : dist(x, spt A) <= r eps}; supporting lemma for
    (4) of Federer 4.2.9, p. 406, in the reduction to eps = 1 by mu_eps
    (p. 406). *)
Lemma deformation_rescaled_support (eps : R) (heps : 0 < eps)
    (heps' : 0 < eps^-1) p q (A : C p) (B : C q) (r : R) :
  spt q B `<=` tube (spt p (current_dilation heps' A)) r ->
  spt q (current_dilation heps B) `<=` tube (spt p A) (r * eps).
Proof.
move=> hBA x /(deformation_dilation_support (he := heps)) [y hy <-].
apply: (deformation_dilation_tube heps
  (deformation_dilation_support (he := heps') (T := A))).
by exists y=> //; exact: hBA.
Qed.

(** Source for [deformation_main_positive]: the conclusions (1), (2),
    (4)-(7) of Federer 4.2.9, p. 406, for m = j + 1 <= n, eps > 0 and
    0 < n, with P = mu_eps# P', Q = mu_eps# Q', S = mu_eps# S', where
    P', Q', S' are the currents of p. 407 for T' = mu_(1/eps)# T and a
    point a in A chosen as on p. 406 outside a given L^n null set N
    ("the general theorem is easily reduced to the special case
    eps = 1 by means of the map mu_eps", p. 406). *)
Lemma deformation_main_positive j (T : C j.+1) (eps : R) (N : set X)
    (heps : 0 < eps) (heps' : 0 < eps^-1) :
  (0 < n)%N -> (j < n)%N -> normal j.+1 T -> Leb N = 0 ->
  exists a, ~ N a /\ cubical_unit_cube a /\
    deformation_theorem_main_conclusions eps T
      (current_dilation heps
        (deformation_skeleton_part a (current_dilation heps' T)))
      (current_dilation heps
        (deformation_boundary_part a (current_dilation heps' T)))
      (current_dilation heps
        (deformation_homotopy_part a (current_dilation heps' T))).
Proof.
move=> hn hjn hT hN.
have hB := normal_current_boundary hT.
have hT' := deformation_dilation_normal heps' hT.
have [a [hNa [ha [hTa [hBa [hIT hIB]]]]]] :=
  deformation_translation_positive hjn hT' hN.
exists a; split=> //; split=> //.
have hdec := deformation_decomposition hn hjn hTa hBa.
have [hnP hnQ hnS] := deformation_normal_positive hn hjn hTa hBa.
have [hPm hdPm hQm hSm] := deformation_mass_positive hn hjn ha hTa hBa hIT hIB.
have [hsPS hsPQ hsk hsdk] := deformation_support_positive hn hjn ha hTa hBa.
have hpP := deformation_polyhedral_positive hn hjn ha hTa hBa.
have hiP := deformation_integral_positive hn hjn ha hTa hBa.
have hrQ := deformation_rectifiable_boundary_positive hn hjn hTa hBa.
move: (deformation_skeleton_part a (current_dilation heps' T))
  (deformation_boundary_part a (current_dilation heps' T))
  (deformation_homotopy_part a (current_dilation heps' T))
  hdec hnP hnQ hnS hPm hdPm hQm hSm hsPS hsPQ hsk hsdk hpP hiP hrQ.
move=> P' Q' S' hdec hnP hnQ hnS hPm hdPm hQm hSm hsPS hsPQ hsk hsdk hpP hiP.
move=> hrQ.
have hdT' := deformation_dilation_boundary heps' T.
have eT := deformation_dilation_mass_inverse heps' hT.1.1.
have eB := deformation_dilation_mass_inverse heps' hB.1.1.
constructor.
- by split; exact: deformation_dilation_normal.
- apply: (eq_trans (esym (deformation_dilation_cancel heps heps' T))).
  rewrite {1}hdec (deformation_dilation_add heps (P' + Q')).
  rewrite (deformation_dilation_add heps P' Q').
  by rewrite (deformation_dilation_boundary heps S').
- have eP := deformation_dilation_mass_scaled heps hnP.1.1.
  have edP := deformation_dilation_mass_scaled heps
    (normal_current_boundary hnP).1.1.
  have eQ : (M j.+1 (current_dilation heps Q') * ((eps ^+ j.+1)^-1)%:E =
      M j.+1 Q')%E := deformation_dilation_mass_scaled heps hnQ.1.1.
  have eS : (M j.+2 (current_dilation heps S') * ((eps ^+ j.+2)^-1)%:E =
      M j.+2 S')%E := deformation_dilation_mass_scaled heps hnS.1.1.
  rewrite hdT' in hPm hdPm hQm.
  rewrite (deformation_dilation_boundary heps P').
  by split; rewrite ?eP ?edP ?eQ ?eS -?eT -?eB.
- have hP : spt j.+1 P' `<=` tube (spt j.+1 (current_dilation heps' T))
      (2 * n%:R).
    by move=> z hz; apply: hsPS; left.
  have hS : spt j.+2 S' `<=` tube (spt j.+1 (current_dilation heps' T))
      (2 * n%:R).
    by move=> z hz; apply: hsPS; right.
  rewrite hdT' in hsPQ.
  have hdP : spt j (bd j P') `<=`
      tube (spt j (current_dilation heps' (bd j T))) (2 * n%:R).
    by move=> z hz; apply: hsPQ; left.
  have hQ : spt j.+1 Q' `<=`
      tube (spt j (current_dilation heps' (bd j T))) (2 * n%:R).
    by move=> z hz; apply: hsPQ; right.
  rewrite (deformation_dilation_boundary heps P').
  split=> x [hx|hx].
  + exact: (deformation_rescaled_support hP).
  + exact: (deformation_rescaled_support hS).
  + exact: (deformation_rescaled_support hdP).
  + exact: (deformation_rescaled_support hQ).
- rewrite (deformation_dilation_boundary heps P'); split.
  + exact (deformation_dilation_skeleton hsk).
  + exact (deformation_dilation_skeleton hsdk).
  + exact (deformation_dilation_polyhedral heps hpP).
- move=> hI.
  have [hiP' hiQ hiS] := hiP (deformation_dilation_integral heps' hI).
  split.
  + exact (deformation_dilation_integral_polyhedral heps hiP').
  + exact (deformation_dilation_integral heps hiQ).
  + exact (deformation_dilation_integral heps hiS).
- move=> hR; apply: (deformation_dilation_integral heps); apply: hrQ.
  by rewrite hdT'; exact (deformation_dilation_rectifiable heps' hR).
Qed.

(** Source for [deformation_main_zero]: the conclusions (1), (3)-(6)
    of Federer 4.2.9, p. 406, for m = 0, eps > 0 and 0 < n, with
    P = mu_eps# P', Q = 0, S = mu_eps# S', where P' = (sigma_0 o tau_a)#v T'
    and S' are the currents of p. 408 for T' = mu_(1/eps)# T and a point
    a in A chosen as on p. 408 outside a given L^n null set N. *)
Lemma deformation_main_zero (T : C 0%N) (eps : R) (N : set X)
    (heps : 0 < eps) (heps' : 0 < eps^-1) :
  (0 < n)%N -> normal 0%N T -> Leb N = 0 ->
  exists a, ~ N a /\ cubical_unit_cube a /\
    deformation_theorem_main_conclusions_zero eps T
      (current_dilation heps
        (deformation_skeleton_part_zero a (current_dilation heps' T))) 0
      (current_dilation heps
        (deformation_homotopy_part a (current_dilation heps' T))).
Proof.
move=> hn hT hN.
have hT' := deformation_dilation_normal heps' hT.
have [a [hNa [ha hTa]]] := deformation_translation_zero hT' hN.
exists a; split=> //; split=> //.
have hdec := deformation_decomposition_zero hn hTa.
have [hnP hnS hpP hiPS] := deformation_classes_zero hn ha hTa.
have [hPm hSm] := deformation_mass_zero hn ha hTa.
have [hsPS hsk] := deformation_support_zero hn ha hTa.
move: (deformation_skeleton_part_zero a (current_dilation heps' T))
  (deformation_homotopy_part a (current_dilation heps' T))
  hdec hnP hnS hpP hiPS hPm hSm hsPS hsk.
move=> P' S' hdec hnP hnS hpP hiPS hPm hSm hsPS hsk.
have eT := deformation_dilation_mass_inverse heps' hT.1.1.
constructor.
- split; [exact: deformation_dilation_normal|exact: normal_current_zero|].
  exact: deformation_dilation_normal.
- rewrite addr0.
  apply: (eq_trans (esym (deformation_dilation_cancel heps heps' T))).
  rewrite {1}hdec (deformation_dilation_add heps P').
  by rewrite (deformation_dilation_boundary heps S').
- have eP : M 0%N (current_dilation heps P') = M 0%N P'.
    by rewrite deformation_dilation_mass ?expr0 ?mul1e //; exact: hnP.1.1.
  have eS : (M 1%N (current_dilation heps S') * (eps^-1)%:E = M 1%N S')%E.
    by have := deformation_dilation_mass_scaled heps hnS.1.1; rewrite expr1.
  rewrite expr0 invr1 mule1 in eT.
  by split; rewrite ?eP ?eS -?eT.
- have hP : spt 0%N P' `<=` tube (spt 0%N (current_dilation heps' T))
      (2 * n%:R).
    by move=> z hz; apply: hsPS; left.
  have hS : spt 1%N S' `<=` tube (spt 0%N (current_dilation heps' T))
      (2 * n%:R).
    by move=> z hz; apply: hsPS; right.
  move=> x [hx|hx].
  + exact: (deformation_rescaled_support hP).
  + exact: (deformation_rescaled_support hS).
- split; first exact (deformation_dilation_skeleton hsk).
  exact (deformation_dilation_polyhedral heps hpP).
- move=> hI.
  have [hiP hiS] := hiPS (deformation_dilation_integral_zero heps' hI).
  split.
  + exact (deformation_dilation_integral_polyhedral heps hiP).
  + exact: deformation_integral_zero_current.
  + exact (deformation_dilation_integral heps hiS).
Qed.

(** Source for [deformation_main_trivial_positive]: the conclusions
    (1), (2), (4)-(7) of Federer 4.2.9, p. 406, for T = 0, with
    P = Q = S = 0; this is the case m > n, where D_m(R^n) = 0 (4.1.10,
    p. 364). *)
Lemma deformation_main_trivial_positive j (eps : R) (T : C j.+1) :
  T = 0 -> deformation_theorem_main_conclusions eps T 0 0 0.
Proof.
move=> ->; constructor.
- by split; exact: normal_current_zero.
- by rewrite linear0 !addr0.
- by split; rewrite ?linear0 !current_mass_zero !mul0e ?adde0 ?mule0 ?lexx.
- by split; rewrite ?linear0=> x [] /deformation_zero_current_support.
- split.
  + by move=> x /deformation_zero_current_support.
  + by rewrite linear0=> x /deformation_zero_current_support.
  + exact: polyhedral_union_zero.
- move=> _; split; first exact: integral_polyhedral_union_zero.
  + exact: deformation_integral_zero_current.
  + exact: deformation_integral_zero_current.
- by move=> _; exact: deformation_integral_zero_current.
Qed.

(** Source for [deformation_main_zero_dimension]: the conclusions (1),
    (3)-(6) of Federer 4.2.9, p. 406, for m = n = 0 with P = T and
    Q = S = 0: in R^0 every point lies in W'_0 (4.2.5, p. 402), so
    T is a polyhedral chain by 4.2.5, and gamma = 0. *)
Lemma deformation_main_zero_dimension (eps : R) (T : C 0%N) :
  n = 0%N -> 0 < eps -> normal 0%N T ->
  deformation_theorem_main_conclusions_zero eps T T 0 0.
Proof.
move=> hn0 heps hT.
have hW (x : X) : cubical_skeleton n 0 x.
  by rewrite federer_4_2_5_skeleton /= {1}hn0.
have hr : 0 <= 2 * n%:R * eps by rewrite !mulr_ge0 ?ler0n ?(ltW heps).
constructor.
- by split; [exact: hT|exact: normal_current_zero|exact: normal_current_zero].
- by rewrite linear0 !addr0.
- split=> //; rewrite current_mass_zero mul0e.
  apply: mule_ge0; last exact: current_mass_nonnegative.
  by rewrite lee_fin; exact: deformation_gamma_ge0.
- move=> x [hx|/deformation_zero_current_support //].
  exact: (euclidean_closed_support_tube_includes hr).
- split; last exact (deformation_point_polyhedral hT (fun x _ => hW x)).
  move=> x _; exists (eps^-1 *: x); first exact: hW.
  by rewrite scalerA mulfV ?scale1r // lt0r_neq0.
- move=> hI; split.
  + exact (deformation_point_integral_polyhedral hI (fun x _ => hW x)).
  + exact: deformation_integral_zero_current.
  + exact: deformation_integral_zero_current.
Qed.

(** Source for [federer_4_2_9_main]: the deformation theorem of
    Federer 4.2.9, p. 406, conclusions (1)-(7) (all conclusions except
    (8) and (9)), for currents of every degree m in R^n. *)
Theorem federer_4_2_9_main m : deformation_theorem_4_2_9_main_statement h2 n m.
Proof.
case: m=> [|j] hU T eps hT heps.
all: have E : hU = hFull by exact: Prop_irrelevance.
all: subst hU.
all: have heps' : 0 < eps^-1 by rewrite invr_gt0.
all: have hN0 : Leb set0 = 0 :=
  measure_empty (euclidean_lebesgue_is_measure R n).
- case: (posnP n)=> [hn0|hn].
    by exists T, 0, 0; exact: deformation_main_zero_dimension.
  have [a [_ [_ H]]] := @deformation_main_zero T eps set0 heps heps' hn hT hN0.
  by do 3 eexists; exact: H.
- case: (ltnP j n)=> hjn.
    have hn : (0 < n)%N := leq_ltn_trans (leq0n j) hjn.
    have [a [_ [_ H]]] :=
      @deformation_main_positive j T eps set0 heps heps' hn hjn hT hN0.
    by do 3 eexists; exact: H.
  exists 0, 0, 0; apply: deformation_main_trivial_positive.
  exact: current_above_dimension.
Qed.

(** Source for [federer_4_2_9_of_polyhedral_chains]: the deformation
    theorem of Federer 4.2.9, p. 406, conclusions (1)-(9), for currents
    of every degree m in R^n, under
    [deformation_polyhedral_chain_hypothesis] (the step of the proof of
    (8) and (9) on p. 407 that is assumed, not proved). *)
Theorem federer_4_2_9_of_polyhedral_chains
    (H : deformation_polyhedral_chain_hypothesis h2 n) m :
  deformation_theorem_4_2_9_statement h2 n m.
Proof.
case: m=> [|j] hU T eps hT heps.
all: have E : hU = hFull by exact: Prop_irrelevance.
all: subst hU.
all: have heps' : 0 < eps^-1 by rewrite invr_gt0.
- case: (posnP n)=> [hn0|hn].
    exists T, 0, 0.
    case: (deformation_main_zero_dimension hn0 heps hT)=> *.
    constructor=> //; split=> _.
    + exact: polyhedral_union_zero.
    + exact: integral_polyhedral_union_zero.
  have hT' : normal 0%N (current_dilation heps' T) :=
    deformation_dilation_normal heps' hT.
  have [N [hN hNa]] := H 0%N (current_dilation heps' T) (leq0n n).
  have [a [hna [ha Hm]]] := @deformation_main_zero T eps N heps heps' hn hT hN.
  have [h9 h9i] := hNa a hna ha.
  case: Hm=> h1 h2' h3 h4 h5 h6; do 3 eexists; constructor;
    [exact h1|exact h2'|exact h3|exact h4|exact h5|exact h6|split=> hP].
  + apply: (deformation_dilation_polyhedral heps); apply: h9.
    exact (deformation_dilation_polyhedral heps' hP).
  + apply: (deformation_dilation_integral_polyhedral heps); apply: h9i.
    exact (deformation_dilation_integral_polyhedral heps' hP).
- case: (ltnP j n)=> hjn; last first.
    exists 0, 0, 0.
    have hT0 : T = 0 := current_above_dimension (hjn : (n < j.+1)%N) T.
    case: (deformation_main_trivial_positive eps hT0)=> *.
    by constructor=> //; split=> _;
      [exact: polyhedral_union_zero|exact: integral_polyhedral_union_zero|
       exact: polyhedral_union_zero|exact: integral_polyhedral_union_zero].
  have hn : (0 < n)%N := leq_ltn_trans (leq0n j) hjn.
  have hdT' := deformation_dilation_boundary heps' T.
  have [N1 [hN1 hNa1]] := H j (bd j (current_dilation heps' T)) (ltnW hjn).
  have [N2 [hN2 hNa2]] := H j.+1 (current_dilation heps' T) hjn.
  have hN : Leb (N1 `|` N2) = 0.
    exact (measure_null_union (euclidean_lebesgue_is_measure R n) hN1 hN2).
  have [a [hna [ha Hm]]] :=
    @deformation_main_positive j T eps (N1 `|` N2) heps heps' hn hjn hT hN.
  have [h8 h8i] := hNa1 a (fun h => hna (or_introl h)) ha.
  have [h9 h9i] := hNa2 a (fun h => hna (or_intror h)) ha.
  case: Hm=> h1 h2' h3 h4 h5 h6 h7; do 3 eexists; constructor;
    [exact h1|exact h2'|exact h3|exact h4|exact h5|exact h6|exact h7|
     split=> hP|split=> hP].
  + apply: (deformation_dilation_polyhedral heps); apply: h8.
    by rewrite hdT'; exact (deformation_dilation_polyhedral heps' hP).
  + apply: (deformation_dilation_integral_polyhedral heps); apply: h8i.
    rewrite hdT'.
    exact (deformation_dilation_integral_polyhedral heps' hP).
  + apply: (deformation_dilation_polyhedral heps); apply: h9.
    exact (deformation_dilation_polyhedral heps' hP).
  + apply: (deformation_dilation_integral_polyhedral heps); apply: h9i.
    exact (deformation_dilation_integral_polyhedral heps' hP).
Qed.
End DeformationTheorem.
