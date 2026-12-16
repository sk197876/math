(** OpenAI (2026), Lemma 8.1. The cell weights for the signed estimate. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets cardinality functions reals constructive_ereal ereal topology lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerNormInequalities InnerNormDifferential
  RealMetricBackground MetricClosedBalls FiniteSeparatedMetricNetUP EuclideanClosedBallCompact EuclideanUniformBallPacking
  CharacteristicFunctionUP CharacteristicFunctionSealed.
From OpenAI2026aer Require Import RadialKernel RadialWeights MeanCutoff
  InwardCollarDepth InwardCutoffProfile InwardWeightEstimate InwardSignedWeight
  InwardProduct InwardMesh InwardCover InwardTent.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope card_scope.
Local Open Scope ring_scope.

Section InwardCellWeights.
Variables (R : realType) (m : nat).
Local Notation V := (R_n R m).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation B := (@euclidean_inner_product R m).
Local Notation N := (inner_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation depth := (@aer_inward_depth R).
Variables (r h L : R).
Variables (p : nat) (M : R).
Local Notation t := (aer_inward_interior r h).
Local Notation l := (aer_inward_mesh r h L).
Local Notation K := ((4*(L+1))^+m).
Local Notation A := (4+8*K).
Local Notation G := ((p%:R:R)+2*M).
Local Notation D x := (depth r (N x^+2)).
Local Notation w x := (aer_phi p r (N x^+2)).
Variables (k : nat) (z : 'I_k -> X) (f df : R -> R).
Local Notation theta := (@aer_inward_piece R X l k z).
Local Notation bulk := (fun x : X => aer_inward_bulk p r h f (N x^+2)).
Local Notation hit := (fun i x => aer_inward_hit (L* l) (z i) x).
Local Notation J i := (2^+p*w (z i)).
Hypotheses (rp : 0 < r) (hp : 0 < h) (small : 8*h <= 1) (large : 1 <= L)
  (profile : aer_inward_profile f df M)
  (cover : aer_inward_cover r t l L z).
Local Notation cut := (aer_inward_profile_cut profile).
Local Notation centres := (aer_inward_cover_range cover).
Local Notation mesh := (@aer_inward_mesh_size R r h L rp hp small large).
Local Notation cmp := (@aer_inward_cell_weight R m r h L rp hp small large p).
Local Notation room := (@aer_inward_enlargement R m r h L rp hp small large).
Local Notation inn i x := (mdist (z i) x < l).


(** Source for [aer_inward_weight_constant]: blueprint eq:in:bulksigned.
    The same factor works at each centre. *)
Definition aer_inward_weight_constant := 2^+p*(1+A+G).

Local Notation C := aer_inward_weight_constant.

(** Source for [aer_inward_cell_test]: blueprint eq:in:bulksigned.
    Divide the partitioned weight by its bound on the cell. *)
Definition aer_inward_cell_test (i : 'I_k) :=
  @aer_inward_product_test R X (J i) A G (theta i) bulk.

(** Source for [aer_inward_weight_constants]: blueprint eq:in:bulksigned. *)
Lemma aer_inward_weight_constants : [ /\ 0 < A, 0 <= G & 0 < C ].
Proof.
have ln : 0 <= L by move: large; lra.
have kn := exprn_ge0 m (mulr_ge0 (ler0n R 4) (addr_ge0 ln ler01)).
have ap : 0 < A by lra.
have gn : 0 <= G by have := ler0n R p; have := aer_inward_profile_constant profile; lra.
split=> //; rewrite /aer_inward_weight_constant mulr_gt0 ?exprn_gt0 //; lra.
Qed.

(** Source for [aer_inward_weight_piece]: blueprint eq:in:bulksigned.
    Tents with nonzero values are counted in the enlarged balls. *)
Lemma aer_inward_weight_piece i :
  [ /\ (forall x, 0 <= theta i x <= 1),
       (forall x, l <= mdist (z i) x -> theta i x = 0),
       (forall x y, l*`|theta i x-theta i y| <= A*mdist x y) &
       continuous (fun x => (theta i x : real_line_metric R)) ].
Proof.
have [/andP[lp _] _ _ _] := mesh.
have han j x : 0 <= hit j x by rewrite /aer_inward_hit; case: ifP=> _; lra.
have act j x : aer_inward_tent l (z j) x <> 0 -> 1 <= hit j x.
  move=> ne; rewrite /aer_inward_hit.
  have hi := ler_peMl (ltW lp) large.
  have inside : mdist (z j) x <= L* l.
    case: (leP (mdist (z j) x) (L* l))=> // far.
    by exfalso; apply: ne; apply: aer_inward_tent_off; lra.
  by rewrite inside.
have diff := @aer_inward_piece_difference R X l lp k z K hit
  (aer_inward_cover_count cover) han act i.
split.
- exact (@aer_inward_piece_bounds R X l lp k z i).
- move=> x far; apply: aer_inward_piece_off; lra.
- exact diff.
have [ap _ _] := aer_inward_weight_constants.
apply: (@aer_inward_lipschitz_continuous R X _ l A lp ap).
by move=> x y; rewrite mulrC; exact (diff x y).
Qed.

(** Source for [aer_inward_weight_unity]: blueprint eq:in:bulkvariation.
    Both the bulk tests and the fixed comparison test need
    the partition only on the inner ball. *)
Lemma aer_inward_weight_unity x :
  N x <= t \/ 0 < bulk x -> \sum_i theta i x = 1.
Proof.
move=> where0.
have [/andP[lp _] _ _ _] := mesh.
apply: (@aer_inward_piece_sum R X l lp k z x).
apply: (aer_inward_cover_hits cover).
case: where0=> // pos.
have low := @aer_inward_bulk_support R p r h f rp hp small (aer_mean_inner cut)
  (N x) (inner_norm_nonnegative hB x) pos.
by rewrite /aer_inward_interior; lra.
Qed.

(** Source for [aer_inward_weight_cap]: blueprint eq:in:bulksigned. *)
Lemma aer_inward_weight_cap i :
  0 < J i /\ forall x, inn i x -> 0 <= bulk x <= J i.
Proof.
have [/andP[lp _] _ _ _] := mesh.
have ll := ler_peMl (ltW lp) large.
split.
- have same : mdist (z i) (z i) <= L* l by rewrite mdistxx; exact (le_trans (ltW lp) ll).
  have [/andP[pz _] _ _ _] := cmp (centres i) same.
  exact (mulr_gt0 (exprn_gt0 p (ltr0n R 2)) pz).
move=> x near.
have [bn le] := andP (@aer_inward_split_bounds R p r h f
  (aer_mean_range cut) _ (sqr_ge0 (N x))).2.
have [_ _ _ high] := cmp (centres i) (le_trans (ltW near) ll).
by apply/andP; split=> //; exact (le_trans le high).
Qed.

(** Source for [aer_inward_weight_slope]: blueprint eq:in:bulksigned.
    A displacement by one mesh changes the squared depth
    by at most twice the narrow relative depth. *)
Lemma aer_inward_weight_slope i x y :
  inn i x -> inn i y ->
  `|bulk x-bulk y|* l <= J i*(G*mdist x y).
Proof.
move=> nx ny.
have [/andP[lp _] _ _ scale] := mesh.
have ll := ler_peMl (ltW lp) large.
have ex := le_trans (ltW nx) ll.
have ey := le_trans (ltW ny) ll.
have cx := centres i.
have sx := room cx ex.
have sy := room cx ey.
have test := @aer_inward_cell_depth R m r h L rp hp small large.
have [px _ hx] := test _ _ cx ex.
have [py _ hy] := test _ _ cx ey.
have low := @aer_inward_centre_depth R m r h rp _ cx.
have pz := lt_le_trans (exprn_gt0 2 hp) low.
have depth0 := @aer_inward_depth_difference R m r rp x y (ltW sx) (ltW sy).
have bound : `|D x-D y|* l <= 2*h^+2*mdist x y.
  apply: (le_trans (ler_wpM2l (normr_ge0 _) scale)).
  have eqn : `|D x-D y|*(h^+2*r) = h^+2*(`|D x-D y|*r) by ring.
  rewrite eqn; apply: (le_trans (ler_wpM2l (sqr_ge0 h) depth0)).
  by rewrite mulrA [h^+2*2]mulrC.
have val a (pa : 0 < D a) : w a = D a^+p.
  change ((Num.max 0 (D a))^+p = D a^+p).
  by rewrite (max_r (ltW pa)).
have part a (pa : 0 < D a) :
    bulk a = (1-f (D a/h^+2))*D a^+p.
  rewrite /aer_inward_bulk /aer_inward_thin (val _ pa).
  by ring.
rewrite (part _ px) (part _ py) (val _ pz).
apply: (@aer_inward_weight_difference R f df M profile p (D x) (D y) (D (z i))
  (h^+2) l (mdist x y))=> //.
- by rewrite (exprn_gt0 2 hp) low.
- by rewrite (ltW px) hx.
- by rewrite (ltW py) hy.
- exact (ltW lp).
exact (mdist_ge0 x y).
Qed.

(** Source for [aer_inward_cell_signed]: blueprint eq:in:bulksigned.
    The product extended by zero is an admissible weight
    for the signed estimate on the rescaled ball. *)
Theorem aer_inward_cell_signed i :
  aer_inward_signed_weight (z i) l (aer_inward_cell_test i) /\
  forall x, C*w (z i)*aer_inward_cell_test i x = theta i x*bulk x.
Proof.
have [/andP[lp _] _ _ _] := mesh.
have [ap gn _] := aer_inward_weight_constants.
have [span off diff _] := aer_inward_weight_piece i.
have [jp cap] := aer_inward_weight_cap i.
split.
- exact (@aer_inward_product_signed R X (z i) l (J i) A G (theta i) bulk
    lp jp (ltW ap) gn span off diff cap (@aer_inward_weight_slope i)).
move=> x.
have eqn : C*w (z i) = aer_inward_product_scale (J i) A G.
  by rewrite /aer_inward_weight_constant /aer_inward_product_scale mulrAC.
rewrite eqn.
exact (@aer_inward_product_recover R X (J i) A G (theta i) bulk jp (ltW ap) gn x).
Qed.

(** Source for [aer_inward_cell_tent_support]: blueprint eq:in:bulksigned.
    The extra margin allows a linear change of coordinates at
    the centre of the ball. *)
Lemma aer_inward_cell_tent_support i x :
  3* l/4 <= mdist (z i) x -> aer_inward_cell_test i x = 0.
Proof.
move=> far; rewrite /aer_inward_cell_test /aer_inward_product_test.
by rewrite (@aer_inward_piece_off R X l k z i x far) !mul0r.
Qed.
End InwardCellWeights.
