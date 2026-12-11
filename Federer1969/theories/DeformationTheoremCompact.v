(** Federer (1969), 4.2.9, p. 407: deformation chains and pushforwards
    of currents whose support stays away from the zero set of the
    weight.  The proof of (8) and (9) uses that for L^n almost all a
      "tau_a(spt dT) c R^n ~ W''_(n-m)",
    where W''_(n-m) = {u_(m-1) = 0} (4.2.6, p. 404).  Then the weight
    v = (u_(m-1) o tau_a)/n is bounded below by a positive constant c
    on the compact set spt dT, so dT restricted to U_r = {v > r} is dT
    for 0 < r < c, and the limits defining H_v(f, g)dT and f_{#v}dT in
    4.2.2, p. 397, are limits of eventually constant families:
      H_v(f, g)dT = h#([0,1] x dT),  f_{#v}dT = f#dT,
    with h the affine homotopy from f to g, taken on the open set
    {v > 0} (4.1.14, p. 372; 4.1.7, p. 359).  The same holds for T and
    the weight (u_m o tau_a)/n.  The L^n null set of bad translations
    is the one of DeformationTheoremNull.v. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets finmap reals constructive_ereal topology num_normedtype.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct LipschitzUP LipschitzBasic NormOpenDomainLaws
  CompactFiniteCover ArchimedeanReciprocal CurrentDomain CurrentSpaces
  CurrentBoundary CurrentBoundarySupport NormalCurrentBoundary
  CurrentIntegrationCriterion NormalisedCurrentSealed CurrentMassSealed
  CurrentMassBasic CurrentMassFiniteAlgebra CurrentMassRepresentation
  NormalCurrentsUP FlatCurrentsUP IntegralCurrentInclusions
  IntegralCurrentUnionInclusions PolyhedralCurrentUnion
  CurrentMeasurableRestriction CurrentMeasurableRestrictionSupport
  CurrentRadonSupport CurrentSlicesUP MeasureUP MeasureBasic MeasureAlmostUP
  MeasureAlmostBasic DistributionIntegrationRepresentationUP
  NormalisedDistributionRepresentationUP MeasureIntegralBounds
  MeasureIntegralUP SummableRealFunctionUP PartialExtendedOrderLoci
  PartialFunctionPostcomposition MeasureUpperIntegralMonotone
  MeasureUpperIntegralScale EuclideanLebesgueDimensions InnerConvex
  PolyhedralCurrentGenerators PolyhedralOpenRestriction ProjectiveSegmentMaps
  ProjectiveDeformationDegreeGeometry ProjectiveDeformationDegreePolyhedral
  CubicalSkeleton CubicalRetraction AdmissibleDeformationUP
  AdmissibleDeformationLimit AdmissibleDeformationImageMass
  AdmissibleDeformationImage AdmissibleDeformationChainImage
  AdmissibleDeformationChainValue AdmissibleDeformationPushforwardValue
  DeformationTheoremWeight DeformationTheoremAdmissible
  DeformationTheoremMass DeformationTheoremNull.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section DeformationCompactWeight.
Variable R : realType.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Variable u : X -> R.
Hypothesis hu : is_admissible_weight u.

(** Source for [deformation_compact_weight_positive]: supporting lemma
    for Federer 4.2.9, p. 407: a continuous weight u that is positive
    on a compact set K is bounded below on K by a positive constant
    (the open sets {u > 1/(j+1)} cover K, 2.2.3), so that v >= c > 0
    on spt dT once tau_a(spt dT) misses W''_(n-m). *)
Lemma deformation_compact_weight_positive (K : set XT) :
  compact K -> (forall x, K x -> 0 < u x) ->
  exists2 c : R, 0 < c & forall x, K x -> c <= u x.
Proof.
move=> hK hpos.
pose F (j : nat) : set XT := [set x | j.+1%:R^-1 < u x].
have hFo : forall j, [set: nat] j -> open (F j).
  move=> j _.
  exact: ((@continuousP XT (real_line_metric R) _).1
    (admissible_weight_continuous hu) _ (@open_gt R j.+1%:R^-1)).
have hcov : K `<=` \bigcup_(j in [set: nat]) F j.
  move=> x hx; have [j hj] := real_reciprocal_below (hpos x hx).
  by exists j.
have [D _ hKD] := compact_open_finite_cover hK hFo hcov.
exists ((\max_(j <- enum_fset D) j).+1%:R^-1).
  by rewrite invr_gt0 ltr0n.
move=> x hx; have [j hj hxj] := hKD x hx.
apply: ltW (le_lt_trans _ hxj).
rewrite lef_pV2 ?posrE ?ltr0n // ler_nat ltnS.
exact: (@leq_bigmax_seq _ (enum_fset D) xpredT (fun i => i) j hj isT).
Qed.
End DeformationCompactWeight.

Section DeformationCompactAdmissible.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation C p := (@current_space R h2 n Full hFull p).
Local Notation M p T := (@CurrentMass.value R h2 n p Full hFull T).
Local Notation spt p T := (@current_support R h2 n Full hFull p T).
Local Notation normal p T := (@is_normal_current R h2 n Full hFull p T).
Local Notation mu p T hR := (@NormalisedCurrent.measure R h2 n p Full hFull T
  hR).
Variable w : X -> R.

(** Source for [deformation_support_admissible_degree]: if P in
    N_p(R^n) and w >= c > 0 on spt P, then ||P||{w = 0} = 0 (||P|| is
    carried by spt P, 4.1.7, p. 359) and ||P||(w^-p) <= c^-p M(P) < oo,
    so P satisfies the conditions of Federer 4.2.2, p. 397, in degree
    p; used for "T are v admissible", 4.2.9, p. 406, when
    tau_a(spt T) misses W''_(n-m-1), p. 407. *)
Lemma deformation_support_admissible_degree p (P : C p) c :
  normal p P -> 0 < c -> (forall x, spt p P x -> c <= w x) ->
  is_admissible_degree_current w P.
Proof.
move=> hN hc hcw; split=> // hR.
have hm : is_measure (mu p P hR) := distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n p Full hFull P hR)).
have hout := @current_radon_outside_support_null R h2 n p Full hFull P hR.
split.
  apply: (measure_null_subset hm _ hout)=> z /= hz hs.
  by have := hcw _ hs; rewrite hz leNgt hc.
have hci : 0 < c^-1 ^+ p by rewrite exprn_gt0 // invr_gt0.
have hM : (M p P < +oo)%E := (normal_current_flat_finite_mass hN).2.
apply: (@le_lt_trans _ _ ((c^-1 ^+ p)%:E * M p P)%E); last first.
  by apply: lte_mul_pinfty=> //; rewrite lee_fin ltW.
rewrite -(deformation_weight_integral_zero w hR).
rewrite /admissible_weight_integral.
rewrite -(measure_upper_integral_positive_scale hm _ hci).
apply: (measure_upper_integral_monotone hm).
rewrite /measure_almost_everywhere; apply: (measure_null_subset hm _ hout).
move=> z hz /= hs; apply: hz.
have hwz : 0 < w (set_val z) := lt_le_trans hc (hcw _ hs).
exists (admissible_weight_power w p (set_val z))%:E.
exists ((c^-1 ^+ p)%:E * (admissible_weight_power w 0 (set_val z))%:E)%E.
split; first exact/real_total_integrand_graph.
split.
  exists (admissible_weight_power w 0 (set_val z))%:E.
  by split=> //; exact/real_total_integrand_graph.
rewrite -EFinM lee_fin /admissible_weight_power expr0 mulr1.
apply: lerXn2r.
- by rewrite nnegrE invr_ge0 ltW.
- by rewrite nnegrE invr_ge0 ltW.
by rewrite lef_pV2 ?posrE //; exact: hcw.
Qed.

(** Source for [deformation_support_admissible]: if P in N_p(R^n) and
    w >= c > 0 on spt P, then P is a w admissible current in the sense
    of Federer 4.2.2, p. 397, because dP in N_(p-1)(R^n) and
    spt dP c spt P (4.1.7, pp. 358-359); used for "T are v
    admissible, dT are w admissible", 4.2.9, p. 406. *)
Lemma deformation_support_admissible p (P : C p) c :
  normal p P -> 0 < c -> (forall x, spt p P x -> c <= w x) ->
  is_admissible_current w P.
Proof.
case: p P=> [|j] P hN hc hcw /=.
  exact: deformation_support_admissible_degree hN hc hcw.
split; first exact: deformation_support_admissible_degree hN hc hcw.
apply: (@deformation_support_admissible_degree j _ c) => //.
  exact: (@normal_current_boundary R h2 n Full hFull j P hN).
move=> x hx; apply: hcw.
exact: (@current_boundary_support_subset R h2 n j Full hFull P x hx).
Qed.
End DeformationCompactAdmissible.

Section DeformationCompactChains.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n k : nat.
Local Notation X := (R_n R n).
Local Notation Y := (R_n R k).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R k)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation FullY := (fun _ : Y => True).
Local Notation hFullY :=
  (fun (y : Y) (_ : True) => norm_full_domain_interior NY y).
Local Notation C p := (@current_space R h2 n Full hFull p).
Local Notation spt p T := (@current_support R h2 n Full hFull p T).
Variable u : X -> R.
Hypothesis hu : is_admissible_weight u.
Local Notation Ur r := (@current_slice_strict_superlevel R n Full u r).
Local Notation Tr m T hT r :=
  (@current_measurable_restriction R h2 n m Full hFull T hT.1.1.1 (Ur r)
    (@current_slice_strict_superlevel_measurable R h2 n Full hFull u
      (@admissible_weight_continuous R n u hu) m T hT.1.1.1 r)).

(** Source for [deformation_restriction_eventually]: if u > 0 on the
    compact set spt T, then T restricted to U_r = {u > r} equals T for
    all small r (u >= c > 0 on spt T, and ||T|| is carried by spt T,
    4.1.7, p. 359); the restrictions of Federer 4.2.2, p. 397, as used
    in 4.2.9, p. 407. *)
Lemma deformation_restriction_eventually m (T : C m)
    (hT : is_admissible_degree_current u T) :
  (forall x, spt m T x -> 0 < u x) ->
  exists2 c : R, 0 < c & forall r, r < c -> Tr m T hT r = T.
Proof.
move=> hpos.
have [c hc hcu] := deformation_compact_weight_positive hu hT.1.2 hpos.
exists c=> // r hrc.
apply: current_measurable_restriction_support_full=> z hz.
exact: lt_le_trans hrc (hcu _ hz).
Qed.

(** Source for [deformation_degree_chain_compact]: if u > 0 on spt T,
    then H_u(f, g)T = h#([0,1] x T), h the affine homotopy from f to g
    on {u > 0}, because the family defining the limit in Federer 4.2.2,
    p. 397, is eventually constant; used for the affine deformation
    chains of 4.2.9, p. 407. *)
Lemma deformation_degree_chain_compact (f g : X -> Y)
    (hf : is_admissible_function u f) (hg : is_admissible_function u g)
    m (T : C m) (hT : is_admissible_degree_current u T) :
  (forall x, spt m T x -> 0 < u x) ->
  admissible_degree_deformation_chain hu hf hg hT =
    @admissible_chain_image R h2 n k u hu f g hf hg m T.
Proof.
move=> hpos; have [c hc hTr] := deformation_restriction_eventually hT hpos.
apply: admissible_limit_eq=> e he; exists c; split=> // r hr hrc.
rewrite hTr // subrr current_mass_zero lee_fin; exact: ltW.
Qed.

(** Source for [deformation_degree_pushforward_compact]: if u > 0 on
    spt T, then f_{#u}T = f#T (the pushforward of 4.1.14, p. 372, on
    {u > 0}), because the family defining the limit in Federer 4.2.2,
    p. 397, is eventually constant; used for the images
    (sigma_i o tau_a)#v T in 4.2.9, p. 407. *)
Lemma deformation_degree_pushforward_compact (f : X -> Y)
    (hf : is_admissible_function u f) m (T : C m)
    (hT : is_admissible_degree_current u T) :
  (forall x, spt m T x -> 0 < u x) ->
  admissible_degree_pushforward hu hf hT =
    @admissible_image R h2 n k u hu f hf m T.
Proof.
move=> hpos; have [c hc hTr] := deformation_restriction_eventually hT hpos.
apply: admissible_limit_eq=> e he; exists c; split=> // r hr hrc.
rewrite hTr // subrr current_mass_zero lee_fin; exact: ltW.
Qed.
End DeformationCompactChains.

Section DeformationSimplexChain.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n k : nat.
Local Notation X := (R_n R n).
Local Notation Y := (R_n R k).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R k)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation FullY := (fun _ : Y => True).
Local Notation hFullY :=
  (fun (y : Y) (_ : True) => norm_full_domain_interior NY y).
Variable u : X -> R.
Hypothesis hu : is_admissible_weight u.
Local Notation W := (admissible_domain u).
Local Notation hW := (@admissible_domain_interior R n u hu).
Variables f g : X -> Y.
Hypothesis hf : is_admissible_function u f.
Hypothesis hg : is_admissible_function u g.
Variable A : set X.
Hypothesis hAW : A `<=` W.
Hypothesis hA : is_inner_convex A.
Hypotheses (hfA : is_projective_on A f) (hgA : is_projective_on A g).
Hypothesis hfg : is_degree_aware_projective_deformation_plane_geometry A f g.
Local Notation Open p v := (@open_oriented_simplex_current R h2 n p Full hFull
  v).
Local Notation chain p P := (@admissible_chain_image R h2 n k u hu f g hf hg p
  P).

(** Source for [deformation_simplex_chain_integral]: if the vertices
    of an oriented p-simplex lie in a convex set A c {u > 0} on which f
    and g are projective and satisfy the plane condition of 4.1.32,
    then h#([0,1] x [v_0, ..., v_p]) is an integral polyhedral chain,
    by 4.1.32, pp. 392-393 (third proposition); the simplices of
    tau_a(dT) in xi(B) ~ W''_(n-m) and the maps sigma_i, sigma_(i+1) of
    Federer 4.2.9, p. 407 ("(integral) polyhedral affine deformation
    chains from sigma_i to sigma_(i+1)"). *)
Lemma deformation_simplex_chain_integral p (v : 'I_p.+1 -> X) :
  (forall i, A (v i)) ->
  @is_integral_polyhedral_current R h2 k (1 + p) FullY hFullY
    (chain p (Open p v)).
Proof.
move=> hv; rewrite /admissible_chain_image; case: pselect=> [h|_]; last first.
  exact: integral_polyhedral_union_zero.
move: h; rewrite (@open_oriented_simplex_current_restriction R h2 n p Full W
  hFull hW (fun x _ => I) v)=> h.
exact: (@projective_deformation_degree_integral_polyhedral R h2 n k W hW f g
  (admissible_function_local hf) (admissible_function_local hg) A hAW hA hfA
  hgA hfg p v hv h).
Qed.

(** Source for [deformation_simplex_chain_polyhedral]: the real
    polyhedral form of [deformation_simplex_chain_integral], Federer
    4.1.32, p. 393, as used in 4.2.9, p. 407. *)
Lemma deformation_simplex_chain_polyhedral p (v : 'I_p.+1 -> X) :
  (forall i, A (v i)) ->
  @is_polyhedral_current R h2 k (1 + p) FullY hFullY (chain p (Open p v)).
Proof.
move=> hv; apply: integral_polyhedral_union_is_polyhedral.
exact: deformation_simplex_chain_integral.
Qed.
End DeformationSimplexChain.

Section DeformationCompactSteps.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation C p := (@current_space R h2 n Full hFull p).
Local Notation spt p T := (@current_support R h2 n Full hFull p T).
Local Notation normal p T := (@is_normal_current R h2 n Full hFull p T).
Local Notation polyhedral p T :=
  (@is_polyhedral_current R h2 n p Full hFull T).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation u := (@cubical_retraction_weight R n).
Local Notation v := (@deformation_weight R n).
Local Notation g := (@deformation_map R n).
Local Notation hv k a := (@deformation_weight_admissible R n k a).
Local Notation chain k i a hf hg p B :=
  (@admissible_chain_image R h2 n n (v k a) (hv k a) (g i a) (g i.+1 a) hf
    hg p B).
Local Notation image k i a hf p B :=
  (@admissible_image R h2 n n (v k a) (hv k a) (g i a) hf p B).

(** Source for [deformation_weight_gt0]: v_k(x) > 0 whenever
    u_k(x + a) > 0, for the weight v_k = (u_k o tau_a)/n of Federer
    4.2.9, p. 406 (n > 0). *)
Lemma deformation_weight_gt0 k a x : (0 < n)%N ->
  0 < u k (x + a) -> 0 < v k a x.
Proof. by move=> hn hx; rewrite /deformation_weight divr_gt0 ?ltr0n. Qed.

(** Source for [deformation_support_admissible_weight]: if B in
    N_p(R^n) and tau_a(spt B) misses {u_k = 0}, then B is v_k
    admissible, Federer 4.2.9, pp. 406-407 ("T are v admissible, dT are
    w admissible" for a with tau_a(spt dT) c R^n ~ W''_(n-m)). *)
Lemma deformation_support_admissible_weight k a p (B : C p) : (0 < n)%N ->
  normal p B -> (forall x, spt p B x -> 0 < u k (x + a)) ->
  is_admissible_current (v k a) B.
Proof.
move=> hn hB hpos.
have [c hc hcv] := deformation_compact_weight_positive (hv k a) hB.2
  (fun x hx => deformation_weight_gt0 hn (hpos x hx)).
exact: deformation_support_admissible hB hc hcv.
Qed.

(** Source for [deformation_step_compact]: if B in N_p(R^n) and
    tau_a(spt B) misses {u_k = 0}, then H_v_k(g_i, g_(i+1))B is the
    affine chain h#([0,1] x B) from g_i to g_(i+1) on {v_k > 0},
    Federer 4.2.9, p. 407 ("polyhedral affine deformation chains from
    sigma_i to sigma_(i+1)"), by 4.2.2, p. 397. *)
Lemma deformation_step_compact k i a p (B : C p)
    (hf : @is_admissible_function R n n (v k a) (g i a))
    (hg : @is_admissible_function R n n (v k a) (g i.+1 a)) :
  (0 < n)%N -> normal p B -> (forall x, spt p B x -> 0 < u k (x + a)) ->
  deformation_step k i a B = chain k i a hf hg p B.
Proof.
move=> hn hB hpos.
have hA := deformation_support_admissible_weight hn hB hpos.
rewrite (deformation_step_eq hf hg hA) /admissible_deformation_chain.
apply: deformation_degree_chain_compact=> x hx.
exact: deformation_weight_gt0 hn (hpos x hx).
Qed.

(** Source for [deformation_push_compact]: if B in N_p(R^n) and
    tau_a(spt B) misses {u_k = 0}, then (g_i)#v_k B = (g_i)#B, the
    pushforward of B restricted to {v_k > 0}, Federer 4.2.9, p. 407
    ("polyhedral images under the maps sigma_i#"), by 4.2.2, p. 397. *)
Lemma deformation_push_compact k i a p (B : C p)
    (hf : @is_admissible_function R n n (v k a) (g i a)) :
  (0 < n)%N -> normal p B -> (forall x, spt p B x -> 0 < u k (x + a)) ->
  deformation_push k i a B = image k i a hf p B.
Proof.
move=> hn hB hpos.
have hA := deformation_support_admissible_weight hn hB hpos.
rewrite (deformation_push_eq hf hA) /admissible_pushforward.
apply: deformation_degree_pushforward_compact=> x hx.
exact: deformation_weight_gt0 hn (hpos x hx).
Qed.

(** Source for [deformation_polyhedral_compact]: for a polyhedral
    chain B of dimension p there is an L^n null set N such that for
    a not in N the chain B is v_p admissible, every deformation chain
    H_v_p(g_i, g_(i+1))B is the affine chain h#([0,1] x B), and every
    image (g_i)#v_p B is (g_i)#B: "we can choose a so that
    tau_a(spt dT) c R^n ~ W''_(n-m)", Federer 4.2.9, p. 407, with
    W''_(n-p-1) = {u_p = 0} (4.2.6, p. 404). *)
Lemma deformation_polyhedral_compact p (B : C p) : (0 < n)%N ->
  polyhedral p B -> exists N : set X, Leb N = 0 /\ forall a, ~ N a ->
    [/\ is_admissible_current (v p a) B,
      forall i (hf : @is_admissible_function R n n (v p a) (g i a))
        (hg : @is_admissible_function R n n (v p a) (g i.+1 a)),
        deformation_step p i a B = chain p i a hf hg p B &
      forall i (hf : @is_admissible_function R n n (v p a) (g i a)),
        deformation_push p i a B = image p i a hf p B].
Proof.
move=> hn hB.
exists [set a | exists2 y, spt p B y & u p (y + a) = 0]; split.
  exact: deformation_polyhedral_bad_null hB.
move=> a ha.
have hN := real_polyhedral_current_is_normal hB.
have hpos : forall x, spt p B x -> 0 < u p (x + a).
  move=> x hx; rewrite lt0r; apply/andP; split.
    by apply/eqP=> h0; apply: ha; exists x.
  by have /andP [] := federer_4_2_6_weight_bounds p (x + a).
split; first exact: deformation_support_admissible_weight hn hN hpos.
  by move=> i hf hg; exact: deformation_step_compact hn hN hpos.
by move=> i hf; exact: deformation_push_compact hn hN hpos.
Qed.
End DeformationCompactSteps.
