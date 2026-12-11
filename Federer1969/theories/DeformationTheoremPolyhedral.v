(** Federer (1969), 4.2.9, p. 407: "Under these conditions tau_a(dT) is
    expressible as finite sum of polyhedral chains, each with support
    contained in xi(B) ~ W''_(n-m) for some xi in Xi, hence with
    (integral) polyhedral images under the maps sigma_i# ..., and with
    (integral) polyhedral affine deformation chains from sigma_i to
    sigma_(i+1)."  For a polyhedral chain B of degree p < n and a in the
    unit cube with tau_a(spt B) disjoint from W''_(n-p-1) = {u_p = 0},
    spt B lies in finitely many cells
      E = {x : x + a in xi(B n {y_(p+1) >= c})},  xi in Xi,
    and the restrictions of B to intersections of cells are polyhedral
    chains whose simplexes lie in one cell (4.1.32, p. 393).  On a cell,
    g_i and g_(i+1) satisfy the hypotheses of 4.1.32, pp. 392-393, so
    h#([0,1] x [v_0, ..., v_p]) is an integral polyhedral chain for every
    simplex [v_0, ..., v_p] in the cell.  The affine chains depend
    linearly on B, hence each H(g_i, g_(i+1))B and their sum, the
    deformation chain of 4.2.9, are (integral) polyhedral when B is.
    For a in the L^n null set of 4.2.9, p. 407, or B not polyhedral, or
    p = n, nothing is asserted or the chain is zero.  This proves
    [deformation_polyhedral_chain_hypothesis] and the deformation
    theorem [federer_4_2_9] without hypothesis. *)
From mathcomp Require Import all_boot all_order all_algebra all_fingroup
  boolp classical_sets reals constructive_ereal topology lra.
From Federer Require Import ModuleQuotient Hom RealNormUP NormMetric
  NormDifferentialUP NormOpenDomainLaws InnerNorm HilbertFormCompactness
  GrassmannAbbreviations
  EuclideanInnerProduct EuclideanCoordinateMetric SmoothCompactSet ConvexHull
  CurrentDomain CurrentSpaces CurrentOpenRestriction
  CurrentIntegrationCriterion NormalCurrentsUP FlatCurrentsUP FlatCurrentUnion
  CurrentNormalOriginalFlat CurrentAboveDimension
  CurrentAffineChainFullTargetLinear PolyhedralCurrentGenerators
  PolyhedralCurrentAlgebra PolyhedralCurrentUnion PolyhedralNormal
  PolyhedralFiniteHalfspaces FiniteHalfspaceCurrentRestriction
  PolyhedralFiniteCurrentRestriction IntegralCurrentUnionInclusions MeasureUP
  MeasureBasic EuclideanLebesgueDimensions AdmissibleDeformationUP
  AdmissibleDeformationImageMass AdmissibleDeformationImage
  AdmissibleDeformationChainImage AdmissibleDeformationPushforward
  CubicalSkeleton CubicalRetraction CubicalRetractionSymmetry
  CubicalRetractionCentral DeformationTheoremWeight
  DeformationTheoremAdmissible DeformationTheoremDecomposition
  DeformationTheoremStatement DeformationTheoremMain DeformationTheorem
  DeformationTheoremNull DeformationTheoremCompact DeformationTheoremCells
  DeformationTheoremRestriction.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section DeformationChainAlgebra.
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
Local Notation D p := (@current_space R h2 k FullY hFullY p).
Variable u : X -> R.
Hypothesis hu : is_admissible_weight u.
Local Notation W := (admissible_domain u).
Local Notation hW := (@admissible_domain_interior R n u hu).
Local Notation hWFull := (fun (x : X) (_ : W x) => I).
Variables f g : X -> Y.
Hypotheses (hf : is_admissible_function u f)
  (hg : is_admissible_function u g).
Local Notation hFLocal := (@admissible_function_local R n k u f hf).
Local Notation hGLocal := (@admissible_function_local R n k u g hg).
Local Notation Sw p P :=
  (@current_open_restriction R h2 n p W Full hW hFull hWFull P).
Local Notation flatW p T := (@is_flat_current R h2 n p W hW T).
Local Notation chain p P :=
  (@admissible_chain_image R h2 n k u hu f g hf hg p P).

(** Source for [deformation_restriction_comb]: supporting lemma for
    Federer 4.2.9, p. 407: the restriction to {u > 0} of cP + Q is flat
    when those of P and Q are, since the restriction is linear (4.1.7,
    p. 356) and the flat chains form a vector space (4.1.12, p. 368). *)
Lemma deformation_restriction_comb p c (P Q : C p) :
  flatW p (Sw p P) -> flatW p (Sw p Q) -> flatW p (Sw p (c *: P + Q)).
Proof. by move=> hP hQ; rewrite linearP; exact: flat_current_linear_combination.
Qed.

(** Source for [deformation_chain_image_comb]: for P, Q with flat
    restrictions to {u > 0},
      h#([0,1] x (cP + Q)) = c h#([0,1] x P) + h#([0,1] x Q),
    by the linearity of the affine chain of 4.1.14 in full target space
    (4.1.32, p. 393, and 4.2.2, p. 397); supporting lemma for Federer
    4.2.9, p. 407 (finite sums of polyhedral chains). *)
Lemma deformation_chain_image_comb p c (P Q : C p) :
  flatW p (Sw p P) -> flatW p (Sw p Q) ->
  chain p (c *: P + Q) = c *: chain p P + chain p Q.
Proof.
move=> hP hQ.
have hEq : Sw p (c *: P + Q) = c *: Sw p P + Sw p Q by rewrite linearP.
have hSum : flatW p (c *: Sw p P + Sw p Q).
  exact: flat_current_linear_combination.
have hPQ := deformation_restriction_comb c hP hQ.
rewrite (admissible_chain_image_value hf hg hPQ).
rewrite (admissible_chain_image_value hf hg hP).
rewrite (admissible_chain_image_value hf hg hQ).
rewrite (@current_affine_chain_full_congruence R h2 n k p W hW f g hFLocal
  hGLocal _ _ hPQ hSum hEq).
exact: (@current_affine_chain_full_linear R h2 n k p W hW f g hFLocal hGLocal
  c _ _ hP hQ hSum).
Qed.

(** Source for [deformation_chain_image_zero]: h#([0,1] x 0) = 0, Federer
    4.2.2, p. 397; supporting lemma for 4.2.9, p. 407. *)
Lemma deformation_chain_image_zero p : chain p (0 : C p) = 0.
Proof.
have h0 : flatW p (Sw p 0) by rewrite linear0; exact: flat_current_zero.
by have := admissible_chain_image_sub hf hg h0 h0; rewrite !subrr.
Qed.

(** Source for [deformation_chain_pair_zero]: supporting lemma for
    Federer 4.2.9, p. 407: the current 0 has a flat restriction to
    {u > 0}, and h#([0,1] x 0) = 0 has every property G of 0. *)
Lemma deformation_chain_pair_zero p (G : D (1 + p) -> Prop) :
  G 0 -> flatW p (Sw p 0) /\ G (chain p 0).
Proof.
move=> hG; rewrite deformation_chain_image_zero; split=> //.
by rewrite linear0; exact: flat_current_zero.
Qed.

(** Source for [deformation_chain_pair_comb]: supporting lemma for
    Federer 4.2.9, p. 407: if G is closed under real linear
    combinations, then so is the class of P with flat restriction to
    {u > 0} and G(h#([0,1] x P)) (real polyhedral chains, 4.1.22,
    p. 379). *)
Lemma deformation_chain_pair_comb p (G : D (1 + p) -> Prop) :
  (forall c U V, G U -> G V -> G (c *: U + V)) ->
  forall c (P Q : C p), flatW p (Sw p P) /\ G (chain p P) ->
  flatW p (Sw p Q) /\ G (chain p Q) ->
  flatW p (Sw p (c *: P + Q)) /\ G (chain p (c *: P + Q)).
Proof.
move=> hG c P Q [hP hGP] [hQ hGQ]; split.
  exact: deformation_restriction_comb.
by rewrite deformation_chain_image_comb //; exact: hG.
Qed.

(** Source for [deformation_chain_pair_add]: supporting lemma for
    Federer 4.2.9, p. 407: if G is closed under addition, then so is the
    class of P with flat restriction to {u > 0} and G(h#([0,1] x P))
    (integral polyhedral chains, 4.1.22, p. 379). *)
Lemma deformation_chain_pair_add p (G : D (1 + p) -> Prop) :
  (forall U V, G U -> G V -> G (U + V)) ->
  forall P Q : C p, flatW p (Sw p P) /\ G (chain p P) ->
  flatW p (Sw p Q) /\ G (chain p Q) ->
  flatW p (Sw p (P + Q)) /\ G (chain p (P + Q)).
Proof.
move=> hG P Q [hP hGP] [hQ hGQ].
have e : P + Q = 1 *: P + Q by rewrite scale1r.
rewrite e; split; first exact: deformation_restriction_comb.
by rewrite deformation_chain_image_comb // scale1r; exact: hG.
Qed.

(** Source for [deformation_chain_pair_opp]: supporting lemma for
    Federer 4.2.9, p. 407: if G is closed under negation, then so is the
    class of P with flat restriction to {u > 0} and G(h#([0,1] x P))
    (integral polyhedral chains, 4.1.22, p. 379). *)
Lemma deformation_chain_pair_opp p (G : D (1 + p) -> Prop) :
  (forall U, G U -> G (- U)) ->
  forall P : C p, flatW p (Sw p P) /\ G (chain p P) ->
  flatW p (Sw p (- P)) /\ G (chain p (- P)).
Proof.
move=> hG P [hP hGP].
have h0 : flatW p (Sw p 0) by rewrite linear0; exact: flat_current_zero.
have e : - P = -1 *: P + 0 by rewrite addr0 scaleN1r.
rewrite e; split; first exact: deformation_restriction_comb.
rewrite deformation_chain_image_comb // deformation_chain_image_zero.
by rewrite addr0 scaleN1r; exact: hG.
Qed.
End DeformationChainAlgebra.

Section DeformationPolyhedralStep.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n p i : nat.
Hypotheses (hp : (p < n)%N) (hpi : (p <= i)%N) (hin : (i <= n)%N).
Variable a : R_n R n.
Variables (c0 : R) (M : nat).
Hypothesis hc0 : 0 < c0.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation C q := (@current_space R h2 n Full hFull q).
Local Notation spt q T := (@current_support R h2 n Full hFull q T).
Local Notation polyhedral q T :=
  (@is_polyhedral_current R h2 n q Full hFull T).
Local Notation integral_polyhedral q T :=
  (@is_integral_polyhedral_current R h2 n q Full hFull T).
Local Notation rep T :=
  (@is_integration_representable_current R h2 n p Full hFull T).
Local Notation Index := (smooth_compact_set hNX Full).
Local Notation Integral K T :=
  (@integral_polyhedral_current_class R h2 n p Full hFull K T).
Local Notation Real K T :=
  (@polyhedral_current_subspace R h2 n p Full hFull K T).
Local Notation Open vv :=
  (@open_oriented_simplex_current R h2 n p Full hFull vv).
Local Notation hull vv := (@polyhedral_simplex_vertex_hull R n p vv).
Local Notation B := (@cubical_chamber R n).
Local Notation g := (@deformation_map R n).
Local Notation w := (@deformation_weight R n p a).
Local Notation hw := (@deformation_weight_admissible R n p a).
Local Notation W := (admissible_domain w).
Local Notation hW := (@admissible_domain_interior R n w hw).
Local Notation hWFull := (fun (x : X) (_ : W x) => I).
Local Notation hn := (leq_ltn_trans (leq0n p) hp).
Local Notation hf := (@deformation_map_admissible R n p i a hn (ltnW hp) hpi
  (leqW hin)).
Local Notation hg := (@deformation_map_admissible R n p i.+1 a hn (ltnW hp)
  (leqW hpi) hin).
Local Notation chain T := (@admissible_chain_image R h2 n n w hw (g i a)
  (g i.+1 a) hf hg p T).
Local Notation Sw T :=
  (@current_open_restriction R h2 n p W Full hW hFull hWFull T).
Local Notation flatW T := (@is_flat_current R h2 n p W hW T).
Local Notation Ix := ({ffun 'I_n -> 'I_(2 * M).+1} *
  ({ffun 'I_n -> bool} * 'S_n))%type.
Local Notation xi j := (@deformation_cell_symmetry R n M j).
Local Notation hxi j := (@deformation_cell_symmetry_in R n M j).
Local Notation Acell j :=
  [set x : X | (xi j @` [set y : X | B y /\ 0 < y (Ordinal hp)]) (x + a)].
Local Notation Ecell j := (@deformation_cell R n p hp a c0 M j).
Local Notation alpha := (@deformation_cell_form R n p hp M).
Local Notation gamma := (@deformation_cell_bound R n p hp a c0 M).
Local Notation Gint := (fun U : C (1 + p) => integral_polyhedral (1 + p) U).
Local Notation Greal := (fun U : C (1 + p) => polyhedral (1 + p) U).
Local Notation Pint T :=
  (flatW (Sw T%R) /\ integral_polyhedral (1 + p) (chain T%R)).
Local Notation Preal T :=
  (flatW (Sw T%R) /\ polyhedral (1 + p) (chain T%R)).

(** Source for [deformation_cell_generator]: for a compact K in a cell
    E c {x : x + a in xi(B ~ W''_(n-p-1))} and an oriented p-simplex
    [b_0, ..., b_p] with convex hull in K, the restriction of
    [b_0, ..., b_p] to {v_p > 0}, v_p = (u_p o tau_a)/n, is flat and
    h#([0,1] x [b_0, ..., b_p]) is an integral polyhedral chain: Federer
    4.2.9, p. 407 ("each with support contained in xi(B) ~ W''_(n-m)
    ..., hence ... with (integral) polyhedral affine deformation chains
    from sigma_i to sigma_(i+1)"), by 4.1.32, pp. 392-393, applied on
    the convex set {x : x + a in xi(B ~ W''_(n-p-1))} (4.2.6,
    p. 404). *)
Lemma deformation_cell_generator (j : Ix) (K : Index) (vv : 'I_p.+1 -> X) :
  smooth_compact_carrier K `<=` Ecell j ->
  hull vv `<=` smooth_compact_carrier K -> Pint (Open vv).
Proof.
move=> hKE hvK.
have hEA : Ecell j `<=` Acell j := fun x hx => deformation_cell_inside hc0 hx.
have hAW : Acell j `<=` W :=
  @deformation_cell_domain R n p hp a (xi j) (hxi j) hn.
have hgen := @integral_polyhedral_current_generator R h2 n p Full hFull K vv
  hvK.
have [hN hS] := integral_polyhedral_current_normal_support hgen.
split.
  apply: (admissible_restriction_flat hw (current_normal_original_flat hN)).
  by move=> x /hS /hKE /hEA /hAW.
apply: (@deformation_simplex_chain_integral R h2 n n w hw (g i a) (g i.+1 a)
  hf hg (Acell j) hAW (@deformation_cell_convex R n p hp a (xi j) (hxi j))
  (@deformation_cell_projective R n p hp a (xi j) (hxi j) i hpi (leqW hin))
  (@deformation_cell_projective R n p hp a (xi j) (hxi j) i.+1 (leqW hpi)
    hin)
  (@deformation_cell_plane R n p hp a (xi j) (hxi j) i hpi hin) p vv).
move=> l; apply: hEA; apply: hKE; apply: hvK.
by apply: convex_hull_includes; exists l.
Qed.

(** Source for [deformation_step_cover_integral]: if T is an integral
    polyhedral p-chain whose support lies in the union of the cells,
    then h#([0,1] x T) is an integral polyhedral chain: T is a finite
    sum of integral polyhedral chains each supported in one cell, which
    are spanned by simplexes in that cell, Federer 4.2.9, p. 407
    ("tau_a(dT) is expressible as finite sum of polyhedral chains, each
    with support contained in xi(B) ~ W''_(n-m)"), with 4.1.32,
    p. 393. *)
Lemma deformation_step_cover_integral (T : C p) :
  integral_polyhedral p T ->
  (forall y, spt p T y -> exists j : Ix, Ecell j y) ->
  integral_polyhedral (1 + p) (chain T).
Proof.
move=> [K hTK] hcov.
have hP0 : Pint 0 := @deformation_chain_pair_zero R h2 n n w hw (g i a)
  (g i.+1 a) hf hg p Gint (@integral_polyhedral_union_zero R h2 n (1 + p)
    Full hFull).
have hPadd : forall U V : C p, Pint U -> Pint V -> Pint (U + V) :=
  @deformation_chain_pair_add R h2 n n w hw (g i a) (g i.+1 a) hf hg p Gint
    (fun U V hU hV => integral_polyhedral_union_add hU hV).
have hPopp : forall U : C p, Pint U -> Pint (- U) :=
  @deformation_chain_pair_opp R h2 n n w hw (g i a) (g i.+1 a) hf hg p Gint
    (fun U hU => integral_polyhedral_union_negate hU).
have hPiece : forall (j : Ix) (L : Index) (U : C p),
    smooth_compact_carrier L `<=` Ecell j -> Integral L U -> Pint U.
  move=> j L U hLE hU.
  apply: (@deformation_integral_span R h2 n p L (fun U : C p => Pint U) hP0
    hPadd hPopp _ U hU).
  by move=> vv hvL; exact: deformation_cell_generator hLE hvL.
have hS : spt p T `<=`
    @deformation_polytope_union R n _ _ alpha gamma (index_enum Ix).
  move=> y /hcov [j hj]; exists j; first exact: mem_index_enum.
  exact: hj.
exact: (@deformation_polytope_cover R h2 n p (fun L U => Integral L U)
  (fun L U hU => (integral_polyhedral_current_normal_support hU).1.1.1)
  (fun q a' c' L U hU hR =>
    integral_polyhedral_finite_halfspace_restriction a' c' hU hR)
  (fun U : C p => Pint U) hP0 hPadd hPopp _ _ alpha gamma hPiece
  (index_enum Ix) K T hTK hS).2.
Qed.

(** Source for [deformation_step_cover_real]: if T is a polyhedral
    p-chain whose support lies in the union of the cells, then
    h#([0,1] x T) is a polyhedral chain: T is a finite sum of polyhedral
    chains each supported in one cell, which are real combinations of
    simplexes in that cell, Federer 4.2.9, p. 407 ("tau_a(dT) is
    expressible as finite sum of polyhedral chains, each with support
    contained in xi(B) ~ W''_(n-m)"), with 4.1.32, p. 393. *)
Lemma deformation_step_cover_real (T : C p) :
  polyhedral p T -> (forall y, spt p T y -> exists j : Ix, Ecell j y) ->
  polyhedral (1 + p) (chain T).
Proof.
move=> [K hTK] hcov.
have hG : forall c (U V : C (1 + p)), polyhedral (1 + p) U ->
    polyhedral (1 + p) V -> polyhedral (1 + p) (c *: U + V).
  by move=> c U V hU hV; exact: polyhedral_union_linear_combination.
have hP0 : Preal 0 := @deformation_chain_pair_zero R h2 n n w hw (g i a)
  (g i.+1 a) hf hg p Greal (@polyhedral_union_zero R h2 n (1 + p) Full hFull).
have hPcomb : forall c (U V : C p), Preal U -> Preal V ->
    Preal (c *: U + V) :=
  @deformation_chain_pair_comb R h2 n n w hw (g i a) (g i.+1 a) hf hg p Greal
    hG.
have hPadd : forall U V : C p, Preal U -> Preal V -> Preal (U + V).
  by move=> U V hU hV; have := hPcomb 1 U V hU hV; rewrite scale1r.
have hPopp : forall U : C p, Preal U -> Preal (- U).
  by move=> U hU; have := hPcomb (-1) U 0 hU hP0; rewrite addr0 scaleN1r.
have hPiece : forall (j : Ix) (L : Index) (U : C p),
    smooth_compact_carrier L `<=` Ecell j -> Real L U -> Preal U.
  move=> j L U hLE hU.
  apply: (@deformation_real_span R h2 n p L (fun U : C p => Preal U) hP0
    hPcomb _ U hU).
  move=> vv hvL; have [hF hI] := deformation_cell_generator hLE hvL.
  by split=> //; exact: integral_polyhedral_union_is_polyhedral.
have hS : spt p T `<=`
    @deformation_polytope_union R n _ _ alpha gamma (index_enum Ix).
  move=> y /hcov [j hj]; exists j; first exact: mem_index_enum.
  exact: hj.
exact: (@deformation_polytope_cover R h2 n p (fun L U => Real L U)
  (fun L U hU => (real_polyhedral_current_normal_support hU).1.1.1)
  (fun q a' c' L U hU hR =>
    real_polyhedral_finite_halfspace_restriction a' c' hU hR)
  (fun U : C p => Preal U) hP0 hPadd hPopp _ _ alpha gamma hPiece
  (index_enum Ix) K T hTK hS).2.
Qed.
End DeformationPolyhedralStep.

Section DeformationPolyhedralHypothesis.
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
Local Notation polyhedral p T :=
  (@is_polyhedral_current R h2 n p Full hFull T).
Local Notation integral_polyhedral p T :=
  (@is_integral_polyhedral_current R h2 n p Full hFull T).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation u := (@cubical_retraction_weight R n).
Local Notation v := (@deformation_weight R n).
Local Notation hv k a := (@deformation_weight_admissible R n k a).

(** Source for [deformation_step_polyhedral]: for p < n, a polyhedral
    chain B of degree p, and a in the cube A with tau_a(spt B) disjoint
    from W''_(n-p-1) = {u_p = 0}, every deformation chain
    H(sigma_i o tau_a, sigma_(i+1) o tau_a)B, p <= i <= n, is a
    polyhedral chain, and an integral polyhedral chain when B is one:
    Federer 4.2.9, p. 407 ("(integral) polyhedral affine deformation
    chains from sigma_i to sigma_(i+1)").  Here spt B is compact, so
    u_p o tau_a >= c > 0 on spt B and spt B lies in the cells of
    [deformation_cell_cover]. *)
Lemma deformation_step_polyhedral p i a (B : C p) :
  (p < n)%N -> (p <= i)%N -> (i <= n)%N -> @cubical_unit_cube R n a ->
  polyhedral p B -> (forall y, spt p B y -> 0 < u p (y + a)) ->
  polyhedral (1 + p) (deformation_step p i a B) /\
  (integral_polyhedral p B ->
    integral_polyhedral (1 + p) (deformation_step p i a B)).
Proof.
move=> hp hpi hin ha hB hpos.
have hN := real_polyhedral_current_is_normal hB.
rewrite (deformation_step_compact
  (@deformation_map_admissible R n p i a (leq_ltn_trans (leq0n p) hp)
    (ltnW hp) hpi (leqW hin))
  (@deformation_map_admissible R n p i.+1 a (leq_ltn_trans (leq0n p) hp)
    (ltnW hp) (leqW hpi) hin) (leq_ltn_trans (leq0n p) hp) hN hpos).
have hn : (0 < n)%N := leq_ltn_trans (leq0n p) hp.
have [c hc hcv] := deformation_compact_weight_positive (hv p a) hN.2
  (fun x hx => deformation_weight_gt0 hn (hpos x hx)).
have [rho hrho] := admissible_compact_norm_bound hN.2.
pose c0 := c * n%:R.
pose M := (Num.truncn (`|rho| + 1)).+1.
have hc0 : 0 < c0 by rewrite /c0 mulr_gt0 ?ltr0n.
have hcov : forall y, spt p B y ->
    exists j, @deformation_cell R n p hp a c0 M j y.
  move=> y hy; apply: (@deformation_cell_cover R n p hp a c0 M y).
    move=> l.
    have hy1 : `|y l| <= `|rho|.
      apply: le_trans (euclidean_coordinate_norm_bound l y) _.
      exact: le_trans (hrho y hy) (ler_norm rho).
    have hM : `|rho| + 1 < M%:R.
      have /andP [_ h] := truncn_itv (addr_ge0 (normr_ge0 rho) ler01).
      exact: h.
    apply: le_lt_trans (ler_normD _ _) _.
    by have := ha l; lra.
  by have := hcv y hy; rewrite /deformation_weight ler_pdivlMr ?ltr0n.
split.
  exact: (@deformation_step_cover_real R h2 n p i hp hpi hin a c0 M hc0 B hB
    hcov).
move=> hBi.
exact: (@deformation_step_cover_integral R h2 n p i hp hpi hin a c0 M hc0 B
  hBi hcov).
Qed.

(** Source for [deformation_polyhedral_chain_hypothesis_holds]: the step
    of the proof of (8) and (9) of Federer 4.2.9, p. 407: "we can choose
    a so that tau_a(spt dT) c R^n ~ W''_(n-m).  Under these conditions
    tau_a(dT) is expressible as finite sum of polyhedral chains ...,
    hence with (integral) polyhedral images under the maps sigma_i# ...,
    and with (integral) polyhedral affine deformation chains from
    sigma_i to sigma_(i+1)."  The null set is the set of a with
    tau_a(spt B) meeting {u_p = 0} ("has L^n measure 0"); it is empty
    when B is not polyhedral or p = n. *)
Lemma deformation_polyhedral_chain_hypothesis_holds :
  deformation_polyhedral_chain_hypothesis h2 n.
Proof.
move=> p B hpn.
have hm := euclidean_lebesgue_is_measure R n.
case: (ltnP p n)=> [hp|hnp]; last first.
  exists set0; split; first exact: measure_empty hm.
  move=> a _ _.
  have -> : deformation_chain p a B = 0.
    by apply: current_above_dimension; rewrite add1n ltnS.
  split=> _; first exact: polyhedral_union_zero.
  exact: integral_polyhedral_union_zero.
have [hB|hB] := pselect (polyhedral p B); last first.
  exists set0; split; first exact: measure_empty hm.
  move=> a _ _; split=> hB'; exfalso; apply: hB; first exact: hB'.
  exact: integral_polyhedral_union_is_polyhedral hB'.
exists [set a | exists2 y, spt p B y & u p (y + a) = 0].
split; first exact: deformation_polyhedral_bad_null hB.
move=> a haN ha.
have hpos : forall y, spt p B y -> 0 < u p (y + a).
  move=> y hy; rewrite lt_neqAle.
  have /andP [-> _] := federer_4_2_6_weight_bounds p (y + a).
  rewrite andbT eq_sym; apply/eqP=> h0; apply: haN; by exists y.
rewrite /deformation_chain; split.
  move=> _; rewrite big_seq_cond; apply: big_ind=> [|S T hS hT|l /andP [hl _]].
  - exact: polyhedral_union_zero.
  - by have := polyhedral_union_linear_combination 1 hS hT; rewrite scale1r.
  - rewrite mem_index_iota in hl; case/andP: hl=> hpl hln.
    exact: (deformation_step_polyhedral hp hpl hln ha hB hpos).1.
move=> hBi; rewrite big_seq_cond; apply: big_ind=> [|S T hS hT|l /andP [hl _]].
- exact: integral_polyhedral_union_zero.
- exact: integral_polyhedral_union_add.
- rewrite mem_index_iota in hl; case/andP: hl=> hpl hln.
  exact: (deformation_step_polyhedral hp hpl hln ha hB hpos).2 hBi.
Qed.

(** Source for [federer_4_2_9]: the deformation theorem of Federer
    4.2.9, pp. 406-408, for currents of every degree m in R^n, with the
    polyhedral step of the proof of (8) and (9), p. 407, proved in
    [deformation_polyhedral_chain_hypothesis_holds]. *)
Theorem federer_4_2_9 m : deformation_theorem_4_2_9_statement h2 n m.
Proof.
exact: (federer_4_2_9_of_polyhedral_chains
  deformation_polyhedral_chain_hypothesis_holds m).
Qed.
End DeformationPolyhedralHypothesis.
