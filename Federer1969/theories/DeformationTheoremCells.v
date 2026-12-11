(** Federer (1969), 4.2.9, p. 407, with 4.2.6, pp. 403-404: the cells
    xi(B) of the subdivision of R^n and the hypotheses of 4.1.32,
    pp. 392-393, for the pairs (g_i, g_(i+1)), where g_i = sigma_i o
    tau_a for i <= n and g_(n+1) is the identity.  For p < n, xi in Xi
    and the chamber B = {y : 0 <= y_1 <= ... <= y_n <= 1} of 4.2.6 let
      A = {x : x + a in xi(B ~ W''_(n-p-1))},
    where B ~ W''_(n-p-1) = {y in B : y_(p+1) > 0}, because
    u_p(xi(y)) = y_(p+1) for y in B.  Then A is convex and contained in
    {v_p > 0}, v_p = (u_p o tau_a)/n; every g_i, p <= i <= n + 1, is
    projective on A, since sigma_i is projective on xi(B ~ W''_(n-i-1))
    (4.2.6, p. 404), which contains xi(B ~ W''_(n-p-1)) because
    y_(i+1) >= y_(p+1) on B; and (g_i, g_(i+1)), p <= i <= n, satisfies
    the plane hypothesis of 4.1.32.  For i < n the segments from
    sigma_i(x) to sigma_(i+1)(x), x + a in a simplex E, lie in the convex
    hull of xi(c) and the points sigma_i(vertices of E) (4.2.6, p. 404);
    for i = n they lie in the plane spanned by tau_(-a)(E) and a.
    Finally the cells
      E = {x : x + a in xi(B n {y : y_(p+1) >= c})},
    xi = tau_z o (signed permutation), z in (2Z)^n with |z_i| <= 2M,
    are finite intersections of closed halfspaces, are contained in A
    when c > 0, and cover every x with |x_i + a_i| < M and
    u_p(x + a) >= c: x + a lies in z + [-1,1]^n for an even z, and
    [-1,1]^n is the union of the images of B under the signed
    permutations (4.2.6, p. 404). *)
From mathcomp Require Import all_boot all_order all_algebra all_fingroup
  boolp classical_sets reals lra ring.
From Federer Require Import ModuleQuotient Hom GrassmannSubspaces
  GrassmannAbbreviations EuclideanInnerProduct InnerNorm AffineMaps
  AffineSubspaceSpace InnerConvex ConvexHull ProjectiveSegmentMaps
  ProjectiveSimplexHull ProjectiveDeformationDegreeGeometry
  CurrentSimplexFrame PolyhedralCurrentGenerators PolyhedralFiniteHalfspaces
  CubicalSkeletonParity CubicalSkeleton CubicalRetraction
  CubicalRetractionSymmetry CubicalRetractionSignedPermutation
  CubicalRetractionChambers CubicalRetractionCentral AdmissibleDeformationUP
  DeformationTheoremWeight DeformationTheoremPlane.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section DeformationSymmetricCell.
Variable R : realType.
Variables n p : nat.
Hypothesis hp : (p < n)%N.
Local Notation X := (R_n R n).
Local Notation u := (@cubical_retraction_weight R n).
Local Notation sigma := (@cubical_retraction R n).
Local Notation B := (@cubical_chamber R n).
Local Notation Xi := (@cubical_symmetry_group R n).
Local Notation v := (@deformation_weight R n).
Local Notation g := (@deformation_map R n).
Local Notation pp := (Ordinal hp).
Local Notation hull A := (@convex_hull R X A).
Variable a : X.
Variable xi : X -> X.
Hypothesis hxi : Xi xi.
Local Notation D k := [set y : X | B y /\ 0 < y k].
Local Notation A := [set x : X | (xi @` D pp) (x + a)].

(** Source for [deformation_cell_domain]: the set
    A = {x : x + a in xi(B ~ W''_(n-p-1))} lies in {v_p > 0}, since
    v_p(x) = u_p(x + a)/n = y_(p+1)/n for x + a = xi(y), y in B,
    Federer 4.2.6, p. 404, and 4.2.9, p. 406. *)
Lemma deformation_cell_domain : (0 < n)%N -> A `<=` admissible_domain (v p a).
Proof.
move=> hn x [y [hy hyp] e].
have hw : u p (xi y) = y pp :=
  @cubical_weight_symmetry_chamber R n pp xi y hxi hy.
rewrite /admissible_domain /= /deformation_weight -e hw.
by apply: divr_gt0=> //; rewrite ltr0n.
Qed.

(** Source for [deformation_cell_convex]: A is convex, as the translate
    of the convex set xi(B ~ W''_(n-p-1)), Federer 4.2.6, p. 404. *)
Lemma deformation_cell_convex : is_inner_convex A.
Proof.
move=> x y hx hy t ht0 ht1.
have e : (1 - t) *: x + t *: y + a = (1 - t) *: (x + a) + t *: (y + a).
  by rewrite !scalerDr addrACA -scalerDl subrK scale1r.
rewrite /= e.
exact: (@cubical_symmetric_domain_convex R n pp xi hxi _ _ hx hy t ht0 ht1).
Qed.

(** Source for [deformation_cell_sub]: xi(B ~ W''_(n-p-1)) is contained
    in xi(B ~ W''_(n-k-1)) for p <= k, because y_(k+1) >= y_(p+1) on B,
    Federer 4.2.6, p. 404. *)
Lemma deformation_cell_sub (k : 'I_n) : (p <= k)%N ->
  xi @` D pp `<=` xi @` D k.
Proof.
move=> hpk _ [y [hy hyp] <-]; exists y=> //; split=> //.
exact: lt_le_trans hyp (@cubical_chamber_mono R n y pp k hy hpk).
Qed.

(** Source for [deformation_cell_projective]: g_i is projective on A
    for p <= i <= n + 1: sigma_i is projective on xi(B ~ W''_(n-i-1))
    for i < n ("sigma_m is projective on xi(B ~ W''_(n-m-1))", Federer
    4.2.6, p. 404), and g_n = tau_a, g_(n+1) = identity are affine
    (4.1.32, p. 392). *)
Lemma deformation_cell_projective i : (p <= i)%N -> (i <= n.+1)%N ->
  is_projective_on A (g i a).
Proof.
move=> hpi hin.
case: (ltngtP i n)=> [hi|hni|->].
- have hsub := @deformation_cell_sub (Ordinal hi) hpi.
  move=> x y hx hy s hs0 hs1.
  have [t [ht0 [ht1 ht]]] := @federer_4_2_6_retraction_projective R n
    (Ordinal hi) xi hxi _ _ (hsub _ hx) (hsub _ hy) s hs0 hs1.
  exists t; split=> //; split=> //.
  rewrite !(deformation_map_lower _ _ (ltnW hi)).
  have e : (1 - s) *: x + s *: y + a = (1 - s) *: (x + a) + s *: (y + a).
    by rewrite !scalerDr addrACA -scalerDl subrK scale1r.
  by rewrite e; exact: ht.
- have -> : i = n.+1 by apply/eqP; rewrite eqn_leq hin hni.
  rewrite deformation_map_last; apply: projective_affine_map.
  by move=> x y c d hcd.
- rewrite deformation_map_top; apply: projective_affine_map.
  move=> x y c d hcd /=.
  by rewrite !scalerDr addrACA -scalerDl hcd scale1r.
Qed.

(** Source for [deformation_cell_plane]: the pair (g_i, g_(i+1)),
    p <= i <= n, satisfies the plane hypothesis of 4.1.32, pp. 392-393,
    on A.  For i < n: for an m-simplex E with vertices in A the points
    sigma_i(x + a) and sigma_(i+1)(x + a), x in E, lie in the convex hull
    of xi(c) and sigma_i(w_j + a), w_j the vertices ("sigma_m(E) is the
    simplex spanned by the images of the vertices, while sigma_(m+1)(E)
    lies in the convex hull of {xi(c)} u sigma_m(E)", Federer 4.2.6,
    p. 404), hence in an (m+1)-plane.  For i = n the points
    (1 - t)(x + a) + t x = x + (1 - t) a lie in the plane through the
    vertices and w_0 + a. *)
Lemma deformation_cell_plane i : (p <= i)%N -> (i <= n)%N ->
  is_degree_aware_projective_deformation_plane_geometry A (g i a)
    (g i.+1 a).
Proof.
move=> hpi hin.
case: (ltnP i n)=> [hi|hni].
- pose k := Ordinal hi.
  have hsub := @deformation_cell_sub k hpi.
  have hCk := @cubical_symmetric_domain_convex R n k xi hxi.
  have hPk := @federer_4_2_6_retraction_projective R n k xi hxi.
  move=> m hm w _ hw.
  pose w' := fun j => w j + a.
  have hw' : forall j, (xi @` D k) (w' j) := fun j => hsub _ (hw j).
  pose e := xi (@cubical_chamber_vertex R n k).
  pose ww := deformation_family_extend (fun j => sigma i (w' j)) e.
  have [b [Z hZ]] := deformation_hull_plane ww hm.
  exists (affine_coset b Z); split; first by exists b, Z.
  move=> t x /andP [ht0 ht1] hx; apply: hZ.
  have hxa := deformation_hull_translate a hx.
  have himg y : hull [set z | exists j, w' j = z] y ->
      hull [set z | exists j, ww j = z] (sigma i y).
    move=> hy; apply: deformation_hull_extend.
    have hy' : (sigma k @` hull [set z | exists j, w' j = z]) (sigma k y).
      by exists y.
    exact: (@projective_simplex_hull_image R n n m _ (sigma k) w' hCk hw'
      hPk _ hy').
  have hS : [set e] `|` sigma k @` hull [set z | exists j, w' j = z] `<=`
      hull [set z | exists j, ww j = z].
    move=> z [->|[y hy <-]]; first exact: deformation_hull_extend_point.
    exact: (himg _ hy).
  have hxa' : (sigma k.+1 @` hull [set z | exists j, w' j = z])
      (sigma i.+1 (x + a)) by exists (x + a).
  have h2 : hull [set z | exists j, ww j = z] (sigma i.+1 (x + a)).
    apply: (convex_hull_least hS (@convex_hull_convex R X _)).
    exact: (@federer_4_2_6_retraction_simplex_hull R n k xi m w' hxi hw' _
      hxa').
  have h1 := himg _ hxa.
  rewrite (deformation_map_lower a x (ltnW hi)) (deformation_map_lower a x hi).
  exact: (@convex_hull_convex R X _ _ _ h1 h2 t ht0 ht1).
- have -> : i = n by apply/eqP; rewrite eqn_leq hin hni.
  move=> m hm w _ hw.
  pose ww := deformation_family_extend w (w ord0 + a).
  have [b [Z hZ]] := deformation_hull_plane ww hm.
  exists (affine_coset b Z); split; first by exists b, Z.
  move=> t x _ hx.
  have hx' : grassmann_val Z (x - b).
    by apply: (hZ x); apply: deformation_hull_extend; exact: hx.
  have h0 : grassmann_val Z (w ord0 - b).
    apply: (hZ (w ord0)); apply: deformation_hull_extend.
    by apply: convex_hull_includes; exists ord0.
  have ha : grassmann_val Z (w ord0 + a - b).
    by apply: (hZ (w ord0 + a)); exact: deformation_hull_extend_point.
  have e1 : w ord0 + a - b - (w ord0 - b) = a.
    by rewrite opprB addrA subrK addrC addKr.
  have ha' : grassmann_val Z a by rewrite -e1; exact: subspace_sub ha h0.
  have e2 : (1 - t) *: (x + a) + t *: x = x + (1 - t) *: a.
    by rewrite scalerDr addrAC -scalerDl subrK scale1r.
  rewrite deformation_map_top deformation_map_last /=.
  change (grassmann_val Z ((1 - t) *: (x + a) + t *: x - b)).
  rewrite e2 addrAC; apply: (subspace_add hx'); exact: subspace_scale.
Qed.
End DeformationSymmetricCell.

Section DeformationCells.
Variable R : realType.
Variables n p : nat.
Hypothesis hp : (p < n)%N.
Local Notation X := (R_n R n).
Local Notation u := (@cubical_retraction_weight R n).
Local Notation B := (@cubical_chamber R n).
Local Notation Xi := (@cubical_symmetry_group R n).
Local Notation pp := (Ordinal hp).
Variable a : X.
Variable c0 : R.
Variable M : nat.
Local Notation T := ({ffun 'I_n -> 'I_(2 * M).+1}).
Local Notation J := ({ffun 'I_n -> bool} * 'S_n)%type.
Local Notation Ix := (T * J)%type.
Local Notation Q := (bool * bool * 'I_n * 'I_n)%type.
Local Notation S k := (@cubical_signed_permutation R n k.2.1 k.2.2).
Local Notation Sinv k := (@cubical_signed_permutation R n
  (cubical_signed_permutation_inverse k.2.1 k.2.2) k.2.2^-1)%g.

(** Source for [deformation_cell_centre]: the even lattice point
    z = (2(t_i - M))_i, 0 <= t_i <= 2M, of the translation tau_z in Xi,
    Federer 4.2.6, p. 404 ("tau_z in Xi whenever z in Z^n_n"). *)
Definition deformation_cell_centre (t : T) : X :=
  [ffun i => 2 * ((t i : nat)%:R - M%:R)].

(** Source for [deformation_cell_symmetry]: xi = tau_z o (signed
    permutation), an element of Xi, Federer 4.2.6, p. 404. *)
Definition deformation_cell_symmetry (k : Ix) : X -> X :=
  cubical_translation (deformation_cell_centre k.1) \o S k.

(** Source for [deformation_chamber_fun]: the linear parts of the
    inequalities -y_i <= 0, y_i <= 1, y_i - y_j <= 0 (i <= j) and
    -y_(p+1) <= -c defining B n {y_(p+1) >= c}, Federer 4.2.6, p. 404
    (B = {0 <= y_1 <= ... <= y_n <= 1}); supporting definition for
    4.2.9, p. 407. *)
Definition deformation_chamber_fun (t : Q) (y : X) : R^o :=
  match t with
  | (false, false, i, _) => - y i
  | (false, true, i, _) => y i
  | (true, false, i, j) => if (i <= j)%N then y i - y j else 0
  | (true, true, _, _) => - y pp
  end.

(** Source for [deformation_chamber_fun_linear]: linearity of the
    inequality forms; supporting lemma for Federer 4.2.9, p. 407. *)
Lemma deformation_chamber_fun_linear t : linear (deformation_chamber_fun t).
Proof.
move=> c y y'; case: t=> [[[[] []] i] j] /=; rewrite ?ffunE /GRing.scale /=;
  try (case: (i <= j)%N; rewrite /=); ring.
Qed.

(** Source for [deformation_chamber_form]: the inequality forms as
    linear functionals on R^n; supporting definition for Federer 4.2.9,
    p. 407 (4.1.32, p. 393: finite intersections of closed
    halfspaces). *)
Definition deformation_chamber_form (t : Q) : Hom X R^o :=
  @HomMap R X R^o (deformation_chamber_fun t)
    (introT (asboolP _) (deformation_chamber_fun_linear t)).

(** Source for [deformation_chamber_formE]: the value of an inequality
    form; supporting lemma for Federer 4.2.9, p. 407. *)
Lemma deformation_chamber_formE t y :
  deformation_chamber_form t y = deformation_chamber_fun t y.
Proof. by []. Qed.

(** Source for [deformation_chamber_bound]: the right sides 0, 1, 0, -c
    of the inequalities; supporting definition for Federer 4.2.9,
    p. 407. *)
Definition deformation_chamber_bound (t : Q) : R :=
  match t with
  | (false, false, _, _) => 0
  | (false, true, _, _) => 1
  | (true, false, _, _) => 0
  | (true, true, _, _) => - c0
  end.

(** Source for [deformation_chamber_halfspaces]: B n {y_(p+1) >= c} is
    the intersection of the closed halfspaces given by the forms,
    Federer 4.2.6, p. 404; supporting lemma for 4.2.9, p. 407. *)
Lemma deformation_chamber_halfspaces y :
  (forall t, deformation_chamber_form t y <= deformation_chamber_bound t) <->
  (B y /\ c0 <= y pp).
Proof.
split=> [h|[[hb hm] hc] [[[[] []] i] j]]; rewrite ?deformation_chamber_formE.
- split; [split=> [i|i j hij]|].
  + have h1 := h (false, false, i, i); have h2 := h (false, true, i, i).
    rewrite deformation_chamber_formE /= in h1.
    rewrite deformation_chamber_formE /= in h2.
    by rewrite -oppr_le0 h1 h2.
  + have := h (true, false, i, j).
    by rewrite deformation_chamber_formE /= hij /= subr_le0.
  + have := h (true, true, pp, pp).
    by rewrite deformation_chamber_formE /= lerN2.
- by rewrite /= lerN2.
- rewrite /=; case: ifP=> [hij|_]; [rewrite subr_le0; exact: hm|exact: lexx].
- by rewrite /=; case/andP: (hb i).
- by rewrite /= oppr_le0; case/andP: (hb i).
Qed.

(** Source for [deformation_cell_form]: the forms of the cell
    E = {x : xi^-1(x + a) in B n {y_(p+1) >= c}}, x |-> l(xi_0^-1(x)) for
    the linear part xi_0^-1 of xi^-1, indexed by an enumeration of the
    inequalities; supporting definition for Federer 4.2.9, p. 407. *)
Definition deformation_cell_form (k : Ix) (i : 'I_#|{: Q}|) : Hom X R^o :=
  hom_comp (deformation_chamber_form (enum_val i)) (hom_of_linear (Sinv k)).

(** Source for [deformation_cell_formE]: the value of a form of the
    cell; supporting lemma for Federer 4.2.9, p. 407. *)
Lemma deformation_cell_formE k i x : deformation_cell_form k i x =
  deformation_chamber_form (enum_val i) (Sinv k x).
Proof. by []. Qed.

(** Source for [deformation_cell_bound]: the right sides of the
    inequalities of the cell E; supporting definition for Federer 4.2.9,
    p. 407. *)
Definition deformation_cell_bound (k : Ix) (i : 'I_#|{: Q}|) : R :=
  deformation_chamber_bound (enum_val i) -
    deformation_chamber_form (enum_val i)
      (Sinv k (a - deformation_cell_centre k.1)).

(** Source for [deformation_cell]: the cell
    E = {x : x + a in xi(B n {y_(p+1) >= c})}, a finite intersection of
    closed halfspaces (4.1.32, p. 393); the sets xi(B) ~ W''_(n-m) of
    Federer 4.2.9, p. 407, cut off at y_(p+1) = c. *)
Definition deformation_cell (k : Ix) : set X :=
  @polyhedral_finite_halfspaces R n #|{: Q}| (deformation_cell_form k)
    (deformation_cell_bound k).

(** Source for [deformation_cell_mem]: x is in the cell E iff
    y = xi^-1(x + a) lies in B and y_(p+1) >= c; supporting lemma for
    Federer 4.2.9, p. 407. *)
Lemma deformation_cell_mem k x : deformation_cell k x <->
  (B (Sinv k (x + a - deformation_cell_centre k.1)) /\
    c0 <= Sinv k (x + a - deformation_cell_centre k.1) pp).
Proof.
apply: (iff_trans _ (deformation_chamber_halfspaces _)).
have e t : deformation_chamber_form t
    (Sinv k (x + a - deformation_cell_centre k.1)) =
    deformation_chamber_form t (Sinv k x) +
    deformation_chamber_form t (Sinv k (a - deformation_cell_centre k.1)).
  by rewrite -addrA !linearD.
split=> h t.
- have := h (enum_rank t).
  rewrite /deformation_cell_bound deformation_cell_formE enum_rankK.
  by rewrite lerBrDr -e.
- rewrite /deformation_cell_bound deformation_cell_formE lerBrDr -e.
  exact: h.
Qed.

(** Source for [deformation_cell_centre_lattice]: the centre is an even
    lattice point, z in Z^n_n, Federer 4.2.5, p. 401, and 4.2.6,
    p. 404. *)
Lemma deformation_cell_centre_lattice t :
  cubical_lattice n n (deformation_cell_centre t).
Proof.
apply/cubical_even_point_lattice=> i.
rewrite /deformation_cell_centre ffunE.
by apply/cubical_evenP; exists ((t i : nat)%:Z - M%:Z); rewrite intrB -!pmulrn.
Qed.

(** Source for [deformation_cell_symmetry_in]: tau_z o (signed
    permutation) belongs to Xi, Federer 4.2.6, p. 404 ("tau_z in Xi
    whenever z in Z^n_n", the signed permutations, and the group
    property). *)
Lemma deformation_cell_symmetry_in k : Xi (deformation_cell_symmetry k).
Proof.
rewrite /deformation_cell_symmetry.
apply: federer_4_2_6_symmetry_comp.
  exact: federer_4_2_6_translation_symmetry (deformation_cell_centre_lattice _).
exact: federer_4_2_6_signed_permutation_symmetry.
Qed.

(** Source for [deformation_cell_inside]: for c > 0 the cell E lies in
    A = {x : x + a in xi(B ~ W''_(n-p-1))}, Federer 4.2.9, p. 407
    ("support contained in xi(B) ~ W''_(n-m)"). *)
Lemma deformation_cell_inside k x : 0 < c0 -> deformation_cell k x ->
  (deformation_cell_symmetry k @` [set y : X | B y /\ 0 < y pp]) (x + a).
Proof.
move=> hc /deformation_cell_mem [hB hc0].
exists (Sinv k (x + a - deformation_cell_centre k.1)).
  by split=> //; exact: lt_le_trans hc hc0.
rewrite /deformation_cell_symmetry /cubical_translation /=.
by rewrite cubical_signed_permutationKV subrK.
Qed.

(** Source for [deformation_cell_cover]: if |x_i + a_i| < M for all i
    and u_p(x + a) >= c, then x lies in one of the cells: x + a lies in
    z + [-1,1]^n for an even z with |z_i| <= 2M, and [-1,1]^n is the
    union of the images of B under the signed permutations, Federer
    4.2.6, p. 404 (R^n = U{xi(B) : xi in Xi}); then y = xi^-1(x + a) is
    in B and y_(p+1) = u_p(x + a) >= c. *)
Lemma deformation_cell_cover (x : X) : (forall i, `|x i + a i| < M%:R) ->
  c0 <= u p (x + a) -> exists k : Ix, deformation_cell k x.
Proof.
move=> hM hc.
have hM0 : (0 : R) <= M%:R by exact: ler0n.
have e2M : ((2 * M).+1%:R : R) = 2 * M%:R + 1 by rewrite -natr1 natrM.
have hpos i : 0 <= (x i + a i + 1) / 2 + M%:R.
  by have := hM i; rewrite ltr_norml=> /andP [h1 _]; lra.
have hlt i : (Num.truncn ((x i + a i + 1) / 2 + M%:R) < (2 * M).+1)%N.
  rewrite (truncn_lt_nat _ (hpos i)) e2M.
  by have := hM i; rewrite ltr_norml=> /andP [_ h2]; lra.
pose t : T := [ffun i => Ordinal (hlt i)].
have hcube : @cubical_unit_cube R n (x + a - deformation_cell_centre t).
  move=> i; rewrite /deformation_cell_centre /t !ffunE /=.
  have /andP [h1 h2] := truncn_itv (hpos i).
  have e1 : ((Num.truncn ((x i + a i + 1) / 2 + M%:R)).+1%:R : R) =
      (Num.truncn ((x i + a i + 1) / 2 + M%:R))%:R + 1 by rewrite -natr1.
  rewrite e1 in h2.
  rewrite ler_norml; apply/andP; split; lra.
move: hcube; rewrite (@federer_4_2_6_cube_union R n).
move=> [[s pi] _ [y hy /= ey]].
exists (t, (s, pi)); apply/deformation_cell_mem=> /=.
rewrite -ey cubical_signed_permutationK; split=> //.
have hxi := deformation_cell_symmetry_in (t, (s, pi)).
have e : deformation_cell_symmetry (t, (s, pi)) y = x + a.
  by rewrite /deformation_cell_symmetry /= /cubical_translation ey subrK.
by rewrite -(@cubical_weight_symmetry_chamber R n pp _ y hxi hy) e.
Qed.
End DeformationCells.
