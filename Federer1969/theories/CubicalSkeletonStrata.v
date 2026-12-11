(** Federer (1969), 4.2.5, p. 402: "W'_m ~ W'_(m-1) is an m dimensional
    submanifold of class infinity of R^n whose components are the cubes
    W'(z) corresponding to z in Z^n_m".  The stratum is written as
    U{W'(z) : z in Z^n_m}; it equals W'_m ~ W'_(m-1) by
    [federer_4_2_5_stratum] and [federer_4_2_5_stratum0].  Proved here:
    - the coordinate plane {v : v_i = 0 for i not in A} is a member of
      G(n, card A);
    - the stratum is an m dimensional submanifold of class k for every k,
      in the sense of 3.1.19(1): near b in W'(z) the translation by -z
      maps it onto the coordinate plane {v : v_i = 0 for odd z_i};
    - the connected component of the stratum containing a point of W'(z)
      is W'(z). *)
From HB Require Import structures.
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology lra ring.
From Federer Require Import Hom ModuleQuotient SubspaceSums SubspaceCarrier
  GrassmannSubspaces GrassmannAbbreviations FiniteCoordinates LinearRankUP
  LinearInjectiveRank EuclideanInnerProduct InnerNorm RealNormUP NormMetric
  NormDifferentialUP NormDiffeomorphismUP NormDiffeomorphismSourceRestriction
  NormTranslationDiffeomorphism NormBoundedLinearTopology
  InnerNormInequalities HilbertFormCompactness EuclideanSubmanifoldUP
  InnerConvex NormConvexConnected
  CubicalSkeletonParity CubicalSkeleton CubicalRetractionGeometry
  CubicalSkeletonTopology.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section CubicalSkeletonStrata.
Variable R : realType.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Implicit Types (x y z w : X) (m k : nat).

Section CoordinatePlane.
Variable A : {pred 'I_n}.
Local Notation U := (R_n R #|A|).

(** Source for [cubical_plane_embedding]: the linear map of R^(card A)
    onto the coordinate plane {v : v_i = 0 for i not in A}, which
    places the j-th coordinate at the j-th member of A; supporting the
    submanifold assertion of Federer 4.2.5, p. 402. *)
Definition cubical_plane_embedding (u : U) : X :=
  [ffun l => \sum_(j < #|A|) u j * (enum_val j == l)%:R].

Lemma cubical_plane_embedding_is_linear : linear cubical_plane_embedding.
Proof.
move=> a u v; apply/ffunP=> l; rewrite /cubical_plane_embedding !ffunE.
under eq_bigr=> j _ do rewrite !ffunE.
rewrite /GRing.scale /= mulr_sumr -big_split /=.
by apply: eq_bigr=> j _; ring.
Qed.

HB.instance Definition _ :=
  GRing.isLinear.Build R U X *:%R cubical_plane_embedding
    cubical_plane_embedding_is_linear.

Lemma cubical_plane_embedding_val u j :
  cubical_plane_embedding u (enum_val j) = u j.
Proof.
rewrite /cubical_plane_embedding ffunE (bigD1 j) //= eqxx mulr1.
rewrite big1 ?addr0 // => j' hj'.
by rewrite (inj_eq enum_val_inj) (negbTE hj') mulr0.
Qed.

Lemma cubical_plane_embedding_out u l :
  l \notin A -> cubical_plane_embedding u l = 0.
Proof.
move=> hl; rewrite /cubical_plane_embedding ffunE big1 // => j _.
have -> : (enum_val j == l) = false.
  by apply/negbTE; apply: contraNneq hl=> <-; exact: enum_valP.
by rewrite mulr0.
Qed.

(** Source for [cubical_coordinate_plane]: the coordinate plane
    {v : v_i = 0 for i not in A} belongs to G(n, card A) (1.6.2,
    p. 24); supporting the submanifold assertion of Federer 4.2.5,
    p. 402. *)
Lemma cubical_coordinate_plane :
  exists Z : G X #|A|, forall v,
    grassmann_val Z v <-> forall l, l \notin A -> v l = 0.
Proof.
pose L : Hom U X := hom_of_linear cubical_plane_embedding.
have hL u : L u = cubical_plane_embedding u by rewrite hom_of_linearE.
have hinj : injective L.
  move=> u v; rewrite !hL=> e; apply/ffunP=> j.
  have := congr1 (fun F : X => F (enum_val j)) e.
  by rewrite /= !cubical_plane_embedding_val.
have hr := @linear_injective_rank R U X #|A| (@coordinate_basis R #|A|)
  (@coordinate_basisP R #|A|) n (@coordinate_basis R n)
  (@coordinate_basisP R n) L hinj.
exists (@GrassmannSubspace R X #|A| (range_subspace (hom_as_linear L)) hr).
move=> v; split.
- move=> [u hu]; change (v = L u) in hu.
  by move=> l hl; rewrite hu hL cubical_plane_embedding_out.
- move=> hv; exists [ffun j => v (enum_val j)].
  change (v = L [ffun j => v (enum_val j)]); rewrite hL.
  apply/ffunP=> l; case hl: (l \in A); last first.
    have hl' : l \notin A by rewrite hl.
    by rewrite cubical_plane_embedding_out // hv.
  rewrite -[in RHS](enum_rankK_in hl hl) cubical_plane_embedding_val ffunE.
  by rewrite enum_rankK_in.
Qed.

End CoordinatePlane.

(** Source for [federer_4_2_5_stratum_submanifold]: the stratum
    U{W'(z) : z in Z^n_m} = W'_m ~ W'_(m-1) is an m dimensional
    submanifold of class k of R^n for every k, in the sense of 3.1.19(1),
    Federer 4.2.5, p. 402.  Near b in W'(z) the chart is the translation
    by -z on the open cube T_z, and the plane is
    {v : v_i = 0 for odd z_i}. *)
Theorem federer_4_2_5_stratum_submanifold m k :
  @is_euclidean_submanifold R n m k
    (\bigcup_(w in cubical_lattice n m) cubical_cell w).
Proof.
move=> b [z hz hbz].
have [hzi _] := cubical_lattice_integer hz.
pose A := [pred i | cubical_even (z i)].
have hA : #|A| = m by have [-> _] := hz.
case: (cubical_coordinate_plane A); rewrite hA=> Z hZ.
pose T := cubical_open_cube z.
have hTi y : T y -> norm_domain_interior NX T y.
  move=> hy; apply/(norm_domain_interior_neighbourhood hNX T y).
  by move: (@cubical_open_cube_open R n z); rewrite openE=> /(_ y hy).
have hD := norm_diffeomorphism_source_restriction
  (norm_translation_diffeomorphism hNX z k) (U := T) (fun _ _ => I) hTi.
have hbT : T b.
  by move: hbz; rewrite (federer_4_2_5_cell_plane hzi)=> -[].
exists T, (fun v => True /\ T (v + z)), (fun x => x - z), (fun v => v + z), Z.
split; [exact: hTi | exact: hD |].
rewrite setIC (federer_4_2_5_stratum_local hz) (federer_4_2_5_cell_plane hzi).
apply/seteqP; split.
- move=> v [x [hxT hxo] <-]; split; last by split=> //; rewrite subrK.
  apply/hZ=> l; rewrite /A inE=> hl.
  have hlo : cubical_odd (z l).
    by have := cubical_int_parity (hzi l); rewrite (negbTE hl).
  by rewrite !ffunE hxo // subrr.
- move=> v [hvZ [_ hvT]]; exists (v + z); last by rewrite addrK.
  split=> // i hio.
  have hiA : i \notin A by rewrite /A inE (cubical_odd_even hio).
  by rewrite ffunE ((hZ v).1 hvZ i hiA) add0r.
Qed.

(** Source for [federer_4_2_5_skeleton_stratum_submanifold]: the same
    assertion for W'_(m+1) ~ W'_m, Federer 4.2.5, p. 402. *)
Theorem federer_4_2_5_skeleton_stratum_submanifold m k :
  @is_euclidean_submanifold R n m.+1 k
    (cubical_skeleton n m.+1 `\` cubical_skeleton n m).
Proof.
rewrite federer_4_2_5_stratum; exact: federer_4_2_5_stratum_submanifold.
Qed.

(** Source for [federer_4_2_5_skeleton0_submanifold]: the case m = 0,
    W'_0 = W'_0 ~ W'_(-1), Federer 4.2.5, p. 402. *)
Theorem federer_4_2_5_skeleton0_submanifold k :
  @is_euclidean_submanifold R n 0 k (cubical_skeleton n 0).
Proof.
rewrite federer_4_2_5_stratum0; exact: federer_4_2_5_stratum_submanifold.
Qed.

(** Supporting: the stratum meets the closed cube Clos W'(z),
    z in Z^n_m, exactly in W'(z). *)
Lemma cubical_stratum_closed_cell m z : cubical_lattice n m z ->
  (\bigcup_(w in cubical_lattice n m) cubical_cell w) `&`
    cubical_closed_cell z = cubical_cell z.
Proof.
move=> hz; have [hzi hmn] := cubical_lattice_integer hz.
apply/seteqP; split=> x.
- rewrite -cubical_stratum_count=> -[[hx _] hxc].
  have hsub : [pred i | cubical_odd (z i)] \subset
      [pred i | cubical_odd (x i)].
    apply/fintype.subsetP=> i; rewrite !inE=> hzo.
    by have := hxc i; rewrite (negbTE (cubical_odd_even hzo))=> ->.
  have hcard : #|[pred i | cubical_odd (z i)]| =
      #|[pred i | cubical_odd (x i)]|.
    by have [_ hzo] := hz; rewrite hzo hx.
  have heq := subset_cardP hcard hsub.
  move=> i; have := hxc i; case: ifP=> hze // hxi.
  have hxo : ~~ cubical_odd (x i).
    by have := heq i; rewrite !inE (negbTE (cubical_even_odd hze))=> <-.
  by rewrite -(cubical_even_distance_eq hze hxi) cubical_even_distance_lt1.
- move=> hx; split; first by exists z.
  by move=> i; have := hx i; case: ifP=> _ // /ltW.
Qed.

(** Source for [federer_4_2_5_stratum_component]: the component of the
    stratum U{W'(w) : w in Z^n_m} containing a point a of W'(z),
    z in Z^n_m, is W'(z), Federer 4.2.5, p. 402.  The cube W'(z) is
    convex, hence connected; it is relatively open (T_z) and relatively
    closed (Clos W'(z)) in the stratum. *)
Theorem federer_4_2_5_stratum_component m z a :
  cubical_lattice n m z -> cubical_cell z a ->
  @connected_component XT
    (\bigcup_(w in cubical_lattice n m) cubical_cell w) a = cubical_cell z.
Proof.
move=> hz ha; have [hzi _] := cubical_lattice_integer hz.
set S := \bigcup_(w in cubical_lattice n m) cubical_cell w.
have hSa : S a by exists z.
have hcz : @connected XT (cubical_cell z).
  exact: (@norm_inner_convex_connected R X NX hNX _
    (@federer_4_2_5_cell_convex R n z)).
apply/seteqP; split; last first.
  by apply: connected_component_max=> // x hx; exists z.
set C := @connected_component XT S a.
have hCS : C `<=` S := @connected_component_sub XT S a.
have hC : @connected XT C := @component_connected XT S a.
have hCz : C `&` cubical_cell z = C.
  apply: hC.
  - by exists a; split=> //; exact: connected_component_refl.
  - exists (cubical_open_cube z); first exact: cubical_open_cube_open.
    apply/seteqP; split=> x [hxC hx]; split=> //.
    + by move: hx; rewrite (federer_4_2_5_cell_plane hzi)=> -[].
    + rewrite -(federer_4_2_5_stratum_local hz); split=> //.
      exact: hCS.
  - exists (cubical_closed_cell z); first exact: cubical_closed_cell_closed.
    apply/seteqP; split=> x [hxC hx]; split=> //.
    + by move=> i; have := hx i; case: ifP=> _ // /ltW.
    + rewrite -(cubical_stratum_closed_cell hz); split=> //.
      exact: hCS.
by rewrite -hCz=> x [].
Qed.

(** Source for [federer_4_2_5_stratum_components]: every component of
    the stratum is one of the cubes W'(z), z in Z^n_m, Federer 4.2.5,
    p. 402. *)
Theorem federer_4_2_5_stratum_components m a :
  (\bigcup_(w in cubical_lattice n m) cubical_cell w) a ->
  exists2 z, cubical_lattice n m z &
    @connected_component XT
      (\bigcup_(w in cubical_lattice n m) cubical_cell w) a = cubical_cell z.
Proof.
move=> [z hz ha]; exists z=> //; exact: federer_4_2_5_stratum_component.
Qed.

End CubicalSkeletonStrata.
