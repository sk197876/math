(** Menne (2010), proof of Lemma 3.6, p. 381. As for Lemma
    3.2, take a subsequence of the comparison planes in place of
    rotating the varifolds. Uniform mass bounds transfer the tilt
    estimates to the limiting plane, and a strictly larger slope
    below one works on a tail of the subsequence. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets functions reals ereal topology normedtype sequences lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom MetricSubsetBackground FlatCompactnessFilters CompactSupportFunctionUP CompactSupportFunctionLattice
  FunctionLatticeUP MonotoneDaniellIntegralUP MeasureUP MeasureBasic MeasureSplit.
From Allard Require Import AllardGrassmann AllardVarifolds AllardWeakTopology AllardExtendedLimits.
From Menne2010 Require Import ConeLowerBoundLimits ConeLowerBoundProof WeakLimitFlatPlanes.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MultilayerMovingPlanes.
Variables (R : realType) (k l : nat).
Local Notation n := (k+l)%N.
Local Notation E := (R_n R n).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation GB := (grassmann_bundle R n k).
Local Notation G := (projection_grassmann R n k).
Local Notation P T := (set_val T : Hom E E).
Local Notation KC := (@compactly_supported_continuous_functions R GB).

Lemma menne_3_6_moving_plane_tilt_test (V : set GB -> \bar R) (S T : G) (M e : R) (f : GB -> R) :
  is_varifold V -> (V setT <= M%:E)%E -> KC f -> (forall z, 0 <= f z <= 1) ->
  radon_value V (fun z => f z * mdist S z.2) <= e ->
  radon_value V (fun z => f z * mdist T z.2) <= e + mdist T S * M.
Proof.
move=> [measure_V radon_V] mass compact_f unit_f tilt_S.
have compact_T := @menne_ambient_tilt_product_compact R k n T f compact_f.
have compact_S := @menne_ambient_tilt_product_compact R k n S f compact_f.
have lattice := @compactly_supported_continuous_functions_lattice R GB.
have compact_scaled := function_lattice_scale lattice (mdist_ge0 T S) compact_f.
have compact_sum := function_lattice_add lattice compact_S compact_scaled.
have Daniell := radon_value_daniell measure_V radon_V.
apply: le_trans (monotone_daniell_integral_monotone Daniell compact_T compact_sum _) _.
  move=> z; have f0 := (andP (unit_f z)).1.
  rewrite (mulrC (mdist T S)) -mulrDr ler_wpM2l // addrC.
  exact: metric_triangle.
rewrite (radon_value_add measure_V radon_V compact_S compact_scaled).
rewrite (radon_value_scale _ measure_V radon_V compact_f).
apply: lerD; first exact: tilt_S.
apply: ler_wpM2l; first exact: mdist_ge0.
have bound := @radon_value_le_measure R GB V measure_V radon_V f setT 1 compact_f
  (measure_measurable_whole measure_V) ler01 (fun z => (andP (unit_f z)).2)
  (fun z outside => False_ind _ (outside I)).
rewrite mul1e in bound.
by move: (le_trans bound mass); rewrite lee_fin.
Qed.

Theorem menne_3_6_fixed_plane_subsequence (F_ : nat -> {fset X}) (T_ : nat -> G)
    (V_ : nat -> set GB -> \bar R) (e_ : nat -> R) (M s : R) :
  0 <= s < 1 -> (forall j, is_varifold (V_ j)) -> (forall j, (V_ j setT <= M%:E)%E) ->
  (fun j => (e_ j : R^o)) @ \oo --> (0:R^o) ->
  (forall j x y, x \in F_ j -> y \in F_ j -> N (P (T_ j) (y-x)) <= s*N (y-x)) ->
  (forall j f, KC f -> (forall z, 0 <= f z <= 1) ->
    radon_value (V_ j) (fun z => f z * mdist (T_ j) z.2) <= e_ j) ->
  exists (psi : nat -> nat) (T : G) (s' : R) (c : nat -> R),
    [ /\ (forall j, (psi j < psi j.+1)%N), s' < 1,
      (forall j x y, x \in F_ (psi j) -> y \in F_ (psi j) -> N (P T (y-x)) <= s'*N (y-x)),
      (fun j => (c j : R^o)) @ \oo --> (0:R^o) &
      forall j f, KC f -> (forall z, 0 <= f z <= 1) ->
        radon_value (V_ (psi j)) (fun z => f z * mdist T z.2) <= c j ].
Proof.
move=> /andP[s0 s1] is_V mass e_zero slope tilt_bound.
have [phi [T [inc_phi _ cvg_T]]] := @metric_compact_sequence_member R G setT T_
  (@projection_grassmann_compact R n k) (fun _ => I).
pose s' := (s+1)/2.
have s_sum : s'+s' = s+1 by rewrite /s' -splitr.
have s_lt : s < s' by lra.
have s'_one : s' < 1 by lra.
have gap : 0 < s'-s by rewrite subr_gt0.
pose distance j := mdist T (T_ (phi j)).
have distance_zero : (fun j => (distance j : R^o)) @ \oo --> (0:R^o).
  exact: (@menne_grassmann_distance_cvg R k l (fun j => T_ (phi j)) T cvg_T).
have [J _ close] := real_cvg_eventually_lt distance_zero gap.
pose psi j := phi (J+j)%N.
have inc_psi j : (psi j < psi j.+1)%N.
  by rewrite /psi addnS; exact: inc_phi.
pose c j := e_ (psi j) + distance (J+j)%N * M.
exists psi, T, s', c; split=> //.
- move=> j x y Fx Fy.
  have pair := @menne_plane_norm_bound R n k (T_ (psi j)) T (y-x).
  apply: le_trans pair _.
  apply: le_trans (lerD (slope _ _ _ Fx Fy) (lexx _)) _.
  have dist_small := close (J+j)%N (leq_addr j J).
  have slope_small : s+distance (J+j)%N <= s'.
    apply: ltW.
    by move: dist_small; rewrite ltrBrDl.
  rewrite -mulrDl.
  have norm0 : 0 <= N (y-x) := inner_norm_nonnegative IP (y-x).
  exact (@ler_wpM2r R (N (y-x)) norm0 (s+distance (J+j)%N) s' slope_small).
- have e_tail : (fun j => (e_ (psi j) : R^o)) @ \oo --> (0:R^o).
    exact: (cvg_comp psi (fun j => (e_ j : R^o)) (menne_increasing_cvg inc_psi) e_zero).
  have increasing_tail j : (J+j < J+j.+1)%N by rewrite ltn_add2l.
  have dist_tail : (fun j => (distance (J+j)%N : R^o)) @ \oo --> (0:R^o).
    exact: (cvg_comp (fun j => (J+j)%N) (fun j => (distance j : R^o)) (menne_increasing_cvg increasing_tail) distance_zero).
  have zero_scale : (fun j : nat => (distance (J+j)%N * M : R^o)) @ \oo --> (0:R^o).
    by rewrite -[0](@mul0r R M); exact: cvgM dist_tail (cvg_cst M).
  by rewrite /c -[0](@add0r R 0); exact: cvgD e_tail zero_scale.
- move=> j f compact_f unit_f.
  exact: (@menne_3_6_moving_plane_tilt_test (V_ (psi j)) (T_ (psi j)) T M (e_ (psi j)) f
    (is_V _) (mass _) compact_f unit_f (tilt_bound _ f compact_f unit_f)).
Qed.

End MultilayerMovingPlanes.
