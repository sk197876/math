(** Federer (1969), 4.1.31, p.390:
    the literal two coordinates of the
    planar example, in the existing Euclidean
    block identification. These are coordinate
    identities, independent of the new current. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals topology num_normedtype.
From Federer Require Import Hom TensorUP Bilinear RealNormUP NormMetric InnerNorm InnerMetric
  HilbertFormCompactness GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct
  EuclideanOneCoordinate EuclideanCoordinateTopology EuclideanBlockCoordinates
  EuclideanBlockLinear EuclideanBlockLinearMaps EuclideanBlockHomDifference
  PlaneSupremumNormLaws PlanarNonflatGeometry.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory numFieldTopology.Exports.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [planar_nonflat_first_injection_unit]:
    the first scalar unit is e1.
    See Federer 4.1.31, p. 390. *)
Lemma planar_nonflat_first_injection_unit (R : realType) :
  @euclidean_first_injection_map R 1%N 1%N
    (@coordinate_basis R 1%N ord0)=@planar_nonflat_first_vector R.
Proof.
have hIndex : (lshift 1%N (ord0 : 'I_1) : 'I_2)=ord0 by apply: val_inj.
have hBasis:=@euclidean_block_basis_left R 1%N 1%N ord0.
rewrite hIndex in hBasis;exact:esym hBasis.
Qed.

(** Source for [planar_nonflat_second_injection_unit]:
    the second scalar unit is e2.
    See Federer 4.1.31, p. 390. *)
Lemma planar_nonflat_second_injection_unit (R : realType) :
  @euclidean_last_injection_map R 1%N 1%N
    (@coordinate_basis R 1%N ord0)=@planar_nonflat_second_vector R.
Proof.
have hIndex : (rshift 1%N (ord0 : 'I_1) : 'I_2)=ord_max by apply: val_inj.
have hBasis:=@euclidean_block_basis_right R 1%N 1%N ord0.
rewrite hIndex in hBasis;exact:esym hBasis.
Qed.

(** Source for [planar_nonflat_axis_first_coordinate]:
    the printed point (t,0) has first
    coordinate t.
    See Federer 4.1.31, p. 390. *)
Lemma planar_nonflat_axis_first_coordinate (R : realType) (t : R) :
  @planar_nonflat_axis_point R t ord0=t.
Proof.
rewrite /planar_nonflat_axis_point /planar_nonflat_first_vector /coordinate_basis !ffunE eqxx.
change (t*1=t);exact:mulr1.
Qed.

(** Source for [planar_nonflat_axis_second_coordinate]:
    the printed point (t,0) has second
    coordinate zero.
    See Federer 4.1.31, p. 390. *)
Lemma planar_nonflat_axis_second_coordinate (R : realType) (t : R) :
  @planar_nonflat_axis_point R t ord_max=0.
Proof.
rewrite /planar_nonflat_axis_point /planar_nonflat_first_vector /coordinate_basis !ffunE /=.
change (t*0=0);exact:mulr0.
Qed.

(** Source for [planar_nonflat_axis_recover]: every
    point on the printed axis is
    recovered from its first coordinate.
    See Federer 4.1.31, p. 390. *)
Lemma planar_nonflat_axis_recover (R : realType) (x : R_n R 2%N) :
  @planar_nonflat_axis R x -> @planar_nonflat_axis_point R (x ord0)=x.
Proof.
move=> hSecond; apply/ffunP=> i.
have [->|->] := plane_coordinate_index_cases i.
- exact: planar_nonflat_axis_first_coordinate.
- by rewrite planar_nonflat_axis_second_coordinate; symmetry; exact: hSecond.
Qed.

(** Source for [planar_nonflat_axis_block_point]: the
    scalar Cartesian insertion is literally (t,0).
    See Federer 4.1.31, p. 390. *)
Lemma planar_nonflat_axis_block_point (R : realType) (t : R) :
  @euclidean_block_join R 1%N 1%N (@euclidean_one_embed R t,0)=
    @planar_nonflat_axis_point R t.
Proof.
have hScalar : @euclidean_one_embed R t=t*:(@coordinate_basis R 1%N ord0).
  apply/ffunP=>i;rewrite /euclidean_one_embed /coordinate_basis !ffunE (ord1 i) eqxx.
  change (t=t*1);by rewrite mulr1.
change (@euclidean_first_injection_map R 1%N 1%N (@euclidean_one_embed R t)=
  t*:(@planar_nonflat_first_vector R)).
by rewrite hScalar (linZ (hom_linear (@euclidean_first_injection_map R 1%N 1%N)))
  planar_nonflat_first_injection_unit.
Qed.

(** Source for [planar_nonflat_axis_point_continuous]:
    the original axis parametrisation is continuous
    in the existing Euclidean topology.
    See Federer 4.1.31, p. 390. *)
Lemma planar_nonflat_axis_point_continuous (R : realType) :
  continuous (fun t : R^o =>
    (@planar_nonflat_axis_point R t : inner_metric_space (@euclidean_inner_productP R 2%N))).
Proof.
apply: euclidean_map_continuous=> i.
have [->|->] := plane_coordinate_index_cases i.
- have -> : (fun t : R^o => @planar_nonflat_axis_point R t ord0)=(fun t=>t).
    apply: funext=> t; exact: planar_nonflat_axis_first_coordinate.
  by move=>t;exact:cvg_id.
- have -> : (fun t : R^o => @planar_nonflat_axis_point R t ord_max)=(fun _=>0).
    apply: funext=> t; exact: planar_nonflat_axis_second_coordinate.
  exact: cst_continuous.
Qed.

(** Source for [planar_nonflat_axis_image]: the
    original axis is the whole first-block
    image, for the earlier flat section law.
    See Federer 4.1.31, p. 390. *)
Lemma planar_nonflat_axis_image (R : realType) :
  @planar_nonflat_axis R=
    (@euclidean_first_injection_map R 1%N 1%N) @` (fun _=>True).
Proof.
apply: funext=> x; apply: propext; split.
- move=> hx; exists (@euclidean_one_embed R (x ord0)); first exact: Logic.I.
  exact: (eq_trans (planar_nonflat_axis_block_point (x ord0))
    (planar_nonflat_axis_recover hx)).
- move=> [t _ <-].
  have -> : @euclidean_first_injection_map R 1%N 1%N t=
      @planar_nonflat_axis_point R (@euclidean_one_project R t).
    rewrite -{1}(@euclidean_one_projectK R t).
    exact:(@planar_nonflat_axis_block_point R (@euclidean_one_project R t)).
  exact: planar_nonflat_axis_second_coordinate.
Qed.

(** Source for [planar_nonflat_first_block_coordinate]:
    the first scalar block reads x1.
    See Federer 4.1.31, p. 390. *)
Lemma planar_nonflat_first_block_coordinate (R : realType) (x : R_n R 2%N) :
  @euclidean_one_project R (@euclidean_first_block_map R 1%N 1%N x)=x ord0.
Proof.
have hIndex : (lshift 1%N (ord0 : 'I_1) : 'I_2)=ord0 by apply: val_inj.
by rewrite /euclidean_one_project /euclidean_first_block_map
  /euclidean_first_block ffunE hIndex.
Qed.

(** Source for [planar_nonflat_last_block_zero]: the
    last scalar block vanishes exactly on
    the printed horizontal axis.
    See Federer 4.1.31, p. 390. *)
Lemma planar_nonflat_last_block_zero (R : realType) (x : R_n R 2%N) :
  @euclidean_last_block_map R 1%N 1%N x=0 <-> x ord_max=0.
Proof.
have hIndex : (rshift 1%N (ord0 : 'I_1) : 'I_2)=ord_max by apply: val_inj.
split.
- move=> h; have hValue := congr1 (fun y : R_n R 1%N => y ord0) h.
  by rewrite /euclidean_last_block_map /euclidean_last_block !ffunE hIndex in hValue.
- move=> h; apply/ffunP=> i.
  by rewrite /euclidean_last_block_map /euclidean_last_block !ffunE (ord1 i) hIndex h.
Qed.
