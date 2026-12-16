(** Menne (2010), proof of Lemma 3.12(1)–(2), pp. 387–389.
    The orthogonal change of coordinates preserves the cone mass
    at the prescribed angle and the mass on closed balls. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets functions reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm Hom
  OrthogonalMaps MetricClosedBalls CoveringFamilyUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardImageVarifoldUP AllardImageVarifold.
From Menne2010 Require Import MultilayerStatements MultilayerOrthogonalVarifold.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MultilayerHeightOrthogonalMass.
Variables (R : realType) (k l : nat).
Local Notation n := (k+l)%N.
Local Notation E := (R_n R n).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation GB := (grassmann_bundle R n k).
Local Notation P S := (set_val S : Hom E E).
Local Notation K x p := (@metric_closed_ball R X x p).
Variables (S T : projection_grassmann R n k) (u : {linear E -> E}).
Local Notation Fwd := (fun x : X => (u x : X)).
Local Notation DF := (fun _ : E => hom_of_linear u).
Local Notation image V := (@image_varifold R n k u DF V).
Hypothesis orthogonal_u : is_orthogonal_map (@euclidean_inner_product R n) (@euclidean_inner_product R n) u.
Hypothesis aligns : forall x, P T (u x) = u (P S x).

Lemma menne_3_12_orthogonal_distance (x y : X) : mdist (Fwd x) (Fwd y) = mdist x y.
Proof. by rewrite !inner_metric_distanceE -linearB (orthogonal_map_norm IP IP orthogonal_u). Qed.

Lemma menne_3_12_orthogonal_projected_distance (x y : X) : N (P T (u y-u x)) = N (P S (y-x)).
Proof. by rewrite -linearB aligns (orthogonal_map_norm IP IP orthogonal_u). Qed.

Lemma menne_3_12_orthogonal_closed_ball_mass (V : set GB -> \bar R) (y : X) (p : R) :
  is_varifold V -> varifold_weight (image V) (K (Fwd y) p) = varifold_weight V (K y p).
Proof.
move=> is_V; rewrite (@menne_3_11_orthogonal_weight R n k u orthogonal_u V _ is_V).
congr (varifold_weight V _); apply/seteqP; split=> x;
  by rewrite /preimage /metric_closed_ball /mkset /= menne_3_12_orthogonal_distance.
Qed.

Theorem menne_3_12_orthogonal_closed_union_mass (V : set GB -> \bar R) (F : {fset X}) (p : R) :
  is_varifold V ->
  let F' : {fset X} := [fset Fwd x | x in F]%fset in
  varifold_weight (image V) (\bigcup_(x in [set` F']) K x p) =
    varifold_weight V (\bigcup_(x in [set` F]) K x p).
Proof.
move=> is_V F'; rewrite (@menne_3_11_orthogonal_weight R n k u orthogonal_u V _ is_V).
congr (varifold_weight V _); apply/seteqP; split=> y.
- move=> [x /imfsetP[z Fz equal] close]; subst x; exists z=> //.
  by move: close; rewrite /metric_closed_ball /mkset menne_3_12_orthogonal_distance.
- move=> [z Fz close]; exists (Fwd z); first by apply/imfsetP; exists z.
  by rewrite /metric_closed_ball /mkset menne_3_12_orthogonal_distance.
Qed.

Theorem menne_3_12_orthogonal_cone_union_mass (V : set GB -> \bar R) (F : {fset X}) (zeta : E) (s t : R) :
  is_varifold V ->
  let F' : {fset X} := [fset Fwd x | x in F]%fset in
  varifold_weight (image V) (\bigcup_(x in [set` F']) @menne_cone_part R k l T s x (x+u zeta) t) =
    varifold_weight V (\bigcup_(x in [set` F]) @menne_cone_part R k l S s x (x+zeta) t).
Proof.
move=> is_V F'; rewrite (@menne_3_11_orthogonal_weight R n k u orthogonal_u V _ is_V).
have at_image (x y : X) :
    @menne_cone_part R k l T s (u x) (u x+u zeta) t (Fwd y) <-> @menne_cone_part R k l S s x (x+zeta) t y.
  rewrite /menne_cone_part /metric_open_ball /mkset -linearD menne_3_12_orthogonal_distance
    menne_3_12_orthogonal_projected_distance.
  by rewrite -linearB (orthogonal_map_norm IP IP orthogonal_u).
congr (varifold_weight V _); apply/seteqP; split=> y.
- move=> [x /imfsetP[z Fz equal] close]; subst x; exists z=> //.
  exact: (at_image z y).1 close.
- move=> [x Fx close]; exists (Fwd x); first by apply/imfsetP; exists x.
  exact: (at_image x y).2 close.
Qed.

End MultilayerHeightOrthogonalMass.
