(** Federer (1969), 4.3.18, p. 458. The positive-time preimage
    of the original component is again a whole component of
    the regular analytic difference in the blowup space. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets reals topology ring.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  NormRegularity NormOpenDomainLaws NormClassZeroTopology
  EuclideanOneCoordinate EuclideanBlockNormTopology EuclideanBlockCoordinates
  EuclideanScalarCoordinateMaps NormConvexConnected InnerConvex
  NormAnalyticLocal AnalyticChainBlockCutGeometry
  AnalyticCurrentBlowupMaps AnalyticCurrentBlowupAnalytic AnalyticCurrentBlowupPresentation
  TopologicalProductMaps.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [analytic_blowup_connected_factors]: the connected
    product used for k((0,+∞)×B) in Federer 4.3.18, p. 458.
    Join the vertical copies of the first factor to the fixed
    horizontal copy of the second factor. *)
Local Lemma analytic_blowup_connected_factors
    (X Y : topologicalType) (P : set X) (B : set Y) a b :
  P a -> B b -> connected P -> connected B ->
  connected [set z : (X*Y)%type | P z.1 /\ B z.2].
Proof.
move=> ha hb hP hB.
pose E := (fun y : Y => (a,y)) @` B.
pose L (y : Y) := (fun x : X => (x,y)) @` P.
have hE : connected E.
  apply: connected_continuous_connected hB _; apply: continuous_subspaceT.
  apply: topological_pair_continuous; first exact: cst_continuous.
  by move=> y; exact: cvg_id.
have hL y : connected (L y).
  apply: connected_continuous_connected hP _; apply: continuous_subspaceT.
  apply: topological_pair_continuous; last exact: cst_continuous.
  by move=> x; exact: cvg_id.
have hJ y : B y -> connected (E `|` L y).
  move=> hy; apply: connectedU hE (hL y).
  exists (a,y); split; [by exists y|by exists a].
have e : [set z : (X*Y)%type | P z.1 /\ B z.2] = \bigcup_(y in B) (E `|` L y).
  apply/seteqP; split.
  - move=> [x y] [hx hy]; exists y=> //; right; by exists x.
  - move=> _ [y hy [[v hv <-]|[x hx <-]]]; by split.
rewrite e; apply: bigcup_connected hJ.
exists (a,b)=> y hy; left; by exists b.
Qed.

Section AnalyticCurrentBlowupComponent.
Variable R : realType.
Variable n : nat.
Local Notation X j := (R_n R j).
Local Notation N j := (inner_norm (@euclidean_inner_productP R j)).
Local Notation hN j := (inner_norm_real_norm (@euclidean_inner_productP R j)).
Local Notation T j := (real_norm_metric_space (hN j)).
Local Notation d := (1+n)%N.
Local Notation p := (@analytic_blowup_time R n).
Local Notation q := (@analytic_blowup_space R n).
Local Notation J := (@analytic_blowup_pair R n).
Local Notation e := (@euclidean_one_embed R).
Local Notation pi := (@euclidean_one_project R).
Local Notation h := (@analytic_blowup_product R n).
Local Notation k := (@analytic_blowup_inverse_scaling R n).
Local Notation Z := [set w : T d | 0 < p w].
Local Notation Z1 := [set z : T 1 | 0 < pi z].
Local Notation jn := (@euclidean_block_join R 1 n).

Local Lemma analytic_blowup_time_factor_connected : connected Z1.
Proof.
apply: (@norm_inner_convex_connected R (X 1) (N 1) (hN 1) Z1).
move=> x y hx hy t ht0 ht1.
change (is_true (0 < pi x)) in hx.
change (is_true (0 < pi y)) in hy.
pose L := @euclidean_scalar_coordinate_map R 1 ord0.
change (is_true (0 < hom_as_linear L ((1-t) *: x+t *: y))).
rewrite linearP linearZ.
change (is_true (0 < (1-t) * pi x+t * pi y)).
case: (eqVneq t 0)=> [->|ht]; first by rewrite subr0 mul1r mul0r addr0.
have ht' : 0 < t by rewrite lt_neqAle eq_sym ht ht0.
have h1t : 0 <= 1-t by rewrite subr_ge0.
exact: (ltr_wpDl (mulr_ge0 h1t (ltW hx)) (mulr_gt0 ht' hy)).
Qed.

Local Lemma analytic_blowup_join_time (x : X 1) (y : X n) : p (jn (x,y)) = pi x.
Proof. by rewrite /analytic_blowup_time euclidean_block_joinK. Qed.

Variables S : set (X n).
Variable b : X n.
Hypothesis hb : S b.
Local Notation B := (@connected_component (T n) S b).
Local Notation A := [set w : T d | (0 < p w) /\ B (h w)].
Local Notation S' := [set w : T d | S (h w) /\ p w <> 0].

(** Source for [analytic_blowup_component]: the analytic block A in
    Federer 4.3.18, p. 458. Connectedness comes from the positive-time
    change of coordinates k. Any larger component has positive time
    and maps into B under h. *)
Theorem analytic_blowup_component : A = @connected_component (T d) S' (J 1 b).
Proof.
have hbB := @connected_component_refl (T n) S b hb.
have hA0 : A (J 1 b).
  split; first by rewrite analytic_blowup_pair_time ltr01.
  by rewrite /analytic_blowup_product analytic_blowup_pair_time analytic_blowup_pair_space scale1r.
have hAS : A `<=` S'.
  move=> w [hp hw]; split; first exact: (@connected_component_sub (T n) S b _ hw).
  by move=> e0; move: hp; rewrite e0 ltxx.
pose P := [set z : (T 1*T n)%type | Z1 z.1 /\ B z.2].
pose J0 := fun z : (T 1*T n)%type => (jn z : T d).
have hJoin : continuous J0 := @euclidean_block_join_norm_continuous R 1 n.
have hP : connected P := @analytic_blowup_connected_factors (T 1) (T n) Z1 B (e 1) b
  (ltac:(by rewrite /Z1 /= euclidean_one_embedK ltr01)) hbB
  analytic_blowup_time_factor_connected (@component_connected (T n) S b).
have hPZ : J0 @` P `<=` Z.
  move=> w [[x y] [hx hy] <-].
  change (is_true (0 < p (jn (x,y)))).
  by rewrite analytic_blowup_join_time.
have hK : {within J0 @` P, continuous (fun w : T d => (k w : T d))}.
  apply: continuous_in_subspaceT=> w hw.
  exact: (@norm_class_zero_continuous_at R (X d) (X d) (N d) (N d)
    (hN d) (hN d) Z k w
    (norm_class_continuous (norm_analytic_class_all_orders
      (@analytic_blowup_inverse_scaling_analytic R n) 0%N))
    (@hPZ w (set_mem hw))).
have hAeq : k @` (J0 @` P) = A.
  apply/seteqP; split.
  - move=> _ [w [[x y] [hx hy] <-] <-].
    have ht : 0 < p (jn (x,y)) by rewrite analytic_blowup_join_time.
    split; first by rewrite /analytic_blowup_inverse_scaling analytic_blowup_pair_time.
    by rewrite analytic_blowup_product_inverse_scaling // /analytic_blowup_space euclidean_block_joinK.
  - move=> w [hw hB]; exists (J (p w) (h w)); last first.
      by rewrite /analytic_blowup_product analytic_blowup_inverse_scaling_product // analytic_blowup_pair_eta.
    exists (e (p w), h w); last by [].
    by split; first rewrite /Z1 /= euclidean_one_embedK.
have hAcon : connected A.
  rewrite -hAeq; apply: connected_continuous_connected _ hK.
  exact: connected_continuous_connected hP (continuous_subspaceT hJoin).
pose C := @connected_component (T d) S' (J 1 b).
have hAC : A `<=` C := @connected_component_max (T d) S' A (J 1 b) hA0 hAS hAcon.
have hCS : C `<=` S' := @connected_component_sub (T d) S' (J 1 b).
have hCC : connected C := @component_connected (T d) S' (J 1 b).
have hP0 : C (J 1 b) := hAC _ hA0.
have hPositive := @analytic_block_connected_positive_cut R d setT C p (J 1 b)
  (fun w _ => @norm_full_domain_interior R (X d) (N d) w)
  (@analytic_blowup_time_analytic R n) hCC (subsetT C) hP0 hA0.1
  (fun w hw => (hCS w hw).2).
have hImage : h @` C `<=` B.
  apply: (@connected_component_max (T n) S _ b).
  - exists (J 1 b); first exact: hP0.
    by rewrite /analytic_blowup_product analytic_blowup_pair_time analytic_blowup_pair_space scale1r.
  - by move=> _ [w hw <-]; exact: (hCS w hw).1.
  - exact: connected_continuous_connected hCC
      (continuous_subspaceT (@analytic_blowup_product_continuous R n)).
apply/seteqP; split; first exact: hAC.
move=> w hw; split; first exact: hPositive w hw.
apply: hImage; by exists w.
Qed.

(** Source for [analytic_blowup_component_closure]: the containment
    Clos A ⊂ h⁻¹(Clos B) in Federer 4.3.18, p. 458. *)
Lemma analytic_blowup_component_closure :
  @closure (T d) A `<=` h @^-1` (@closure (T n) B).
Proof.
have hClosed : @closed (T d) (h @^-1` (@closure (T n) B)).
  have hB : @closed (T n) (@closure (T n) B) := @closed_closure (T n) B.
  exact ((@continuous_closedP (T d) (T n) h).1
    (@analytic_blowup_product_continuous R n) (@closure (T n) B) hB).
have h := @closureS (T d) A (h @^-1` (@closure (T n) B))
  (fun w hw => @subset_closure (T n) B (h w) hw.2).
by rewrite -((@closure_id (T d) _).1 hClosed) in h.
Qed.
End AnalyticCurrentBlowupComponent.
