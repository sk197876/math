(** Federer (1969), 4.3.7, p. 443: the maps of the commutative diagram
    associated with a locally Lipschitzian map F : U -> R^n,
    G(x) = (x,F(x)), p(x,y) = x, q(x,y) = y for x in U, y in R^n.

    Representation: U x R^n is the Cartesian domain
    euclidean_cartesian_set U setT of 4.1.8 (p. 360) in R^(N+n), the
    pairs being the block identification of 2.6.5 (p. 120); p and q are
    the first and last block projections of 3.1.18 (p. 229).  Proved:
    U x R^n is open, G maps U into U x R^n, p maps U x R^n into U,
    p o G = 1_U and q o G = F (the commutative diagram), G is locally
    Lipschitzian on U (G = first inclusion + last inclusion o F), p and
    q are locally Lipschitzian, and q is of class infinity (it is
    linear; the remark "the map q of class oo" on p. 443). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct FiniteCoordinates
  LipschitzUP MetricLocalLipschitzComposition NormOpenDomainLaws
  NormFiniteLinearBound NormRegularity NormRegularityOperations
  NormClassOneUP NormLocalLipschitzScalarProduct
  NormLocalLipschitzLinearMaps EuclideanBlockCoordinates
  EuclideanBlockLinearMaps EuclideanCartesianMap EuclideanCartesianLinear
  CurrentCartesianDomain.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SliceGraphMaps.
Variable R:realType.
Variables N n:nat.
Local Notation X:=(R_n R N).
Local Notation Y:=(R_n R n).
Local Notation Z:=(R_n R (N+n)).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R N)).
Local Notation NY:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation NZ:=(inner_norm (@euclidean_inner_productP R (N+n))).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation hNY:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNZ:=
  (inner_norm_real_norm (@euclidean_inner_productP R (N+n))).
Local Notation XT:=(real_norm_metric_space hNX).
Local Notation YT:=(real_norm_metric_space hNY).
Local Notation ZT:=(real_norm_metric_space hNZ).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Variable F:X->Y.
Hypothesis hF:@is_locally_metric_lipschitz R XT YT U F.

(** Source for [slice_graph_domain]: "U x R^n" in the diagram of
    Federer 4.3.7, p. 443, as the Cartesian domain of 4.1.8, p. 360,
    in R^(N+n).  Definition. *)
Definition slice_graph_domain:set Z:=@euclidean_cartesian_set R N n U setT.

(** Source for [slice_graph_domain_open]: U x R^n is open, Federer
    4.1.8, p. 360, applied in 4.3.7, p. 443.  Supporting lemma. *)
Lemma slice_graph_domain_open z:
  slice_graph_domain z->norm_domain_interior NZ slice_graph_domain z.
Proof.
exact:(@current_cartesian_domain_open R N n U setT hU
  (fun b _=>@norm_full_domain_interior R Y NY b) z).
Qed.

(** Source for [slice_graph_map]: "G(x) = (x,F(x))", Federer 4.3.7,
    p. 443.  Definition (block identification of 2.6.5, p. 120). *)
Definition slice_graph_map (x:X):Z:=euclidean_block_join (x,F x).

(** Source for [slice_graph_first]: "p(x,y) = x" composed with G,
    p o G = 1_U in the diagram of Federer 4.3.7, p. 443.  Direct
    formalisation (for every x in R^N). *)
Lemma slice_graph_first x:@euclidean_first_block R N n (slice_graph_map x)=x.
Proof. exact:(congr1 fst (@euclidean_block_joinK R N n (x,F x))). Qed.

(** Source for [slice_graph_last]: "q(x,y) = y" composed with G,
    q o G = F in the diagram of Federer 4.3.7, p. 443.  Direct
    formalisation (for every x in R^N). *)
Lemma slice_graph_last x:@euclidean_last_block R N n (slice_graph_map x)=F x.
Proof. exact:(congr1 snd (@euclidean_block_joinK R N n (x,F x))). Qed.

(** Source for [slice_graph_image]: G maps U into U x R^n, the arrow
    G : U -> U x R^n of Federer 4.3.7, p. 443.  Supporting lemma. *)
Lemma slice_graph_image x:U x->slice_graph_domain (slice_graph_map x).
Proof.
move=>hx;split=>//.
by rewrite -[X in U X]/(@euclidean_first_block R N n _) slice_graph_first.
Qed.

(** Source for [slice_graph_first_image]: p maps U x R^n into U, the
    arrow p : U x R^n -> U of Federer 4.3.7, p. 443.  Supporting
    lemma. *)
Lemma slice_graph_first_image z:
  slice_graph_domain z->U (@euclidean_first_block R N n z).
Proof. by case. Qed.

(** Source for [slice_graph_first_bounded]: p is linear and bounded,
    Federer 3.1.18, p. 229, used in 4.3.7, p. 443.  Supporting
    lemma. *)
Lemma slice_graph_first_bounded:
  norm_bounded_linear NZ NX (@euclidean_first_block_map R N n).
Proof.
exact:(@norm_finite_linear_bounded R Z X NZ NX hNZ hNX (N+n)%N
  (@coordinate_basis R (N+n)) (@coordinate_basisP R (N+n)) _).
Qed.

(** Source for [slice_graph_last_bounded]: q is linear and bounded,
    Federer 3.1.18, p. 229, used in 4.3.7, p. 443.  Supporting
    lemma. *)
Lemma slice_graph_last_bounded:
  norm_bounded_linear NZ NY (@euclidean_last_block_map R N n).
Proof.
exact:(@norm_finite_linear_bounded R Z Y NZ NY hNZ hNY (N+n)%N
  (@coordinate_basis R (N+n)) (@coordinate_basisP R (N+n)) _).
Qed.

(** Source for [slice_graph_first_lipschitz]: p is locally
    Lipschitzian on U x R^n (it is linear), Federer 4.3.7, p. 443,
    where p# is applied.  Supporting lemma. *)
Lemma slice_graph_first_lipschitz:
  @is_locally_metric_lipschitz R ZT XT slice_graph_domain
    (@euclidean_first_block R N n).
Proof.
apply:(@norm_class_one_locally_metric_lipschitz R Z X NZ NX hNZ hNX).
apply:(@norm_class_firstP R Z X NZ NX hNZ hNX _ _).1.
exact:(@norm_class_linear R Z X NZ NX hNZ hNX _ _ 1%N slice_graph_domain_open
  slice_graph_first_bounded).
Qed.

(** Source for [slice_graph_last_lipschitz]: q is locally Lipschitzian
    on U x R^n (it is linear), Federer 4.3.7, p. 443, where q is the
    slicing map.  Supporting lemma. *)
Lemma slice_graph_last_lipschitz:
  @is_locally_metric_lipschitz R ZT YT slice_graph_domain
    (@euclidean_last_block R N n).
Proof.
apply:(@norm_class_one_locally_metric_lipschitz R Z Y NZ NY hNZ hNY).
apply:(@norm_class_firstP R Z Y NZ NY hNZ hNY _ _).1.
exact:(@norm_class_linear R Z Y NZ NY hNZ hNY _ _ 1%N slice_graph_domain_open
  slice_graph_last_bounded).
Qed.

(** Source for [slice_graph_lipschitz]: G is locally Lipschitzian on U
    whenever F is, Federer 4.3.7, p. 443 (needed for G#).  Supporting
    lemma; proof detail supplied: G = i_1 + i_2 o F with the linear
    block inclusions i_1, i_2 of 3.1.18, p. 229, and the local
    Lipschitz calculus of 2.2.7, p. 64. *)
Lemma slice_graph_lipschitz:
  @is_locally_metric_lipschitz R XT ZT U slice_graph_map.
Proof.
have hI1:norm_bounded_linear NX NZ (@euclidean_first_injection_map R N n).
  exact:(@norm_finite_linear_bounded R X Z NX NZ hNX hNZ N
    (@coordinate_basis R N) (@coordinate_basisP R N) _).
have hI2:norm_bounded_linear NY NZ (@euclidean_last_injection_map R N n).
  exact:(@norm_finite_linear_bounded R Y Z NY NZ hNY hNZ n
    (@coordinate_basis R n) (@coordinate_basisP R n) _).
have hL1:=@norm_class_one_locally_metric_lipschitz R X Z NX NZ hNX hNZ U _
  ((@norm_class_firstP R X Z NX NZ hNX hNZ U _).1
    (@norm_class_linear R X Z NX NZ hNX hNZ U _ 1%N hU hI1)).
have hL2:=@norm_class_one_locally_metric_lipschitz R Y Z NY NZ hNY hNZ
  setT _ ((@norm_class_firstP R Y Z NY NZ hNY hNZ setT _).1
    (@norm_class_linear R Y Z NY NZ hNY hNZ setT _ 1%N
      (fun b _=>@norm_full_domain_interior R Y NY b) hI2)).
have hL2F:=@metric_local_lipschitz_composition R XT YT ZT U setT F _
  (fun _ _=>I) hF hL2.
have hSum:=@norm_local_lipschitz_add R X Z NX NZ hNX hNZ U _ _ hL1 hL2F.
have->:slice_graph_map=fun x=>@euclidean_first_injection_map R N n x+
    @euclidean_last_injection_map R N n (F x).
  by apply:funext=>x;exact:euclidean_block_join_sum.
exact:hSum.
Qed.

(** Source for [federer_4_3_7_diagram]: "With every locally
    Lipschitzian map F : U -> R^n we associate the commutative diagram
    [...] where G(x) = (x,F(x)), p(x,y) = x, q(x,y) = y for x in U,
    y in R^n", Federer 4.3.7, p. 443.  Direct formalisation: G maps U
    into U x R^n, p maps U x R^n into U, p o G = 1_U, q o G = F, and
    G, p, q are locally Lipschitzian. *)
Theorem federer_4_3_7_diagram:
  [/\ forall x,U x->slice_graph_domain (slice_graph_map x),
    forall z,slice_graph_domain z->U (@euclidean_first_block R N n z),
    (fun x=>@euclidean_first_block R N n (slice_graph_map x))=id,
    (fun x=>@euclidean_last_block R N n (slice_graph_map x))=F &
    [/\ @is_locally_metric_lipschitz R XT ZT U slice_graph_map,
      @is_locally_metric_lipschitz R ZT XT slice_graph_domain
        (@euclidean_first_block R N n) &
      @is_locally_metric_lipschitz R ZT YT slice_graph_domain
        (@euclidean_last_block R N n)]].
Proof.
split;[exact:slice_graph_image|exact:slice_graph_first_image| | |].
- by apply:funext=>x;exact:slice_graph_first.
- by apply:funext=>x;exact:slice_graph_last.
split;[exact:slice_graph_lipschitz|exact:slice_graph_first_lipschitz|].
exact:slice_graph_last_lipschitz.
Qed.

(** Source for [federer_4_3_7_last_class_infinity]: "Thus slicing T by
    F corresponds to slicing G#T by the map q of class oo", Federer
    4.3.7, p. 443: q is linear, hence of class infinity on U x R^n
    (3.1.11).  Formalisation of the regularity claim of the remark. *)
Theorem federer_4_3_7_last_class_infinity:
  norm_class_all_orders hNZ hNY slice_graph_domain
    (@euclidean_last_block R N n).
Proof.
move=>j;exact:(@norm_class_linear R Z Y NZ NY hNZ hNY _ _ j
  slice_graph_domain_open slice_graph_last_bounded).
Qed.

End SliceGraphMaps.
