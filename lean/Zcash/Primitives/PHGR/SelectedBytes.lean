module

public import Zcash.Primitives.EthLib.Base.ByteOrder
public import Zcash.Primitives.EthLib.Base.Bytes

@[expose] public section

namespace Zcash.Primitives.PHGR

open EthLib.Base

/-- The original 1449-byte production `sprout-verifying.key` stream, not a
converted verification key. The loader binds this literal to the protocol's
SHA-256 identity before using any coordinate. -/
def sproutKeyBytes : ByteArray :=
  ([bytesOfVector (ByteOrder.toBE 32 0x30075339600b17fb80cf0ccec8ef6c3b2fed8a11aa4902c53d8856170ffadd52),
    bytesOfVector (ByteOrder.toBE 32 0x1b85c345f6a506f0d6e3b27f125faa49a9ef9d3db3ff2689d3347a442ee9eaff),
    bytesOfVector (ByteOrder.toBE 32 0x1731a578e3ee9e163bcbca51997cb2e2fb49f104ce0518d1ce2beded61e21306),
    bytesOfVector (ByteOrder.toBE 32 0x02dc24a1fac18d113c34055788b5ee6f6a11ba97ae0cb9459c16fc2ecc3218cc),
    bytesOfVector (ByteOrder.toBE 32 0x23303a8e887bbdfc498bb14cdb64cc6b607de4e1d5c26a75ca18132c223ddf7c),
    bytesOfVector (ByteOrder.toBE 32 0xd600da8f088769a26dbea6dc96d87a41afb71684ae7b038e6f0f939d59bf8dfa),
    bytesOfVector (ByteOrder.toBE 32 0x5228302d7c24407946a26a8c6f389e0ee14bd11ce97fccf1ab4a5b824e342b47),
    bytesOfVector (ByteOrder.toBE 32 0x327f2556e118981fbef18bc7cfd7f30ff567e8c9e64919dd75da16137ee89e9a),
    bytesOfVector (ByteOrder.toBE 32 0x87cd057a88077eb0d929a3d3a8f73f0b15138556ce6af8c9ba5b1b94f5de91ac),
    bytesOfVector (ByteOrder.toBE 32 0x1c9d00d77fe86aac855315f14601cbf65dbc88b1f0c349a89eb418eac9ebce83),
    bytesOfVector (ByteOrder.toBE 32 0x56212430c263c1c65e2a8f1d62326aef2fac469c8f6a3d423a1a7ff1013268c5),
    bytesOfVector (ByteOrder.toBE 32 0x5ec48613ca3016259922434a2f2bc4855dc1bc423691052b476dd2acf0af46fa),
    bytesOfVector (ByteOrder.toBE 32 0xd1056a167cd78237ce5012a500c9243f285ac4fb8c347ab9db60cfcbf6deabb8),
    bytesOfVector (ByteOrder.toBE 32 0x3aa8f61b9e91a8d44778294921f8e4263c14969d1226478c12e2399ce233aca9),
    bytesOfVector (ByteOrder.toBE 32 0x590ce103305d9ce6c7c60b5d10b0f1dc68ab00df0086514f50efbcdc6c9fe052),
    bytesOfVector (ByteOrder.toBE 32 0x3df384620fc636ed65d8ae3534026221fe882025fdc30491603063a906fad626),
    bytesOfVector (ByteOrder.toBE 32 0x215fce481e308abcb09f02b5039f386f4faeaa36f137881c362616febe860d63),
    bytesOfVector (ByteOrder.toBE 32 0x23dbbf86fd104075d97b500a79e320dd75ecc0b2c58b3475427acb54e11b74ba),
    bytesOfVector (ByteOrder.toBE 32 0xd90fed9b5b2dbcd2bbcd6c65ea7f489761c3c763e148279836f52043bcea1f69),
    bytesOfVector (ByteOrder.toBE 32 0x326d15b16309933f3ebe86893b45ee530766dfd7ed0d34a471b76287cfce9e1b),
    bytesOfVector (ByteOrder.toBE 32 0x5f2bb3338e0530cb9c2c785bc6e595fab2f88e7bb28b64f9ec2e0740f85cae3e),
    bytesOfVector (ByteOrder.toBE 32 0x1c9e8dc8c2e222bac9484d6613a0acaf0d26696722e54e43461b87088a8f2533),
    bytesOfVector (ByteOrder.toBE 32 0x7917b8f6fa47183fabc36fbf9c331ca649a7e557ab9de807d4bfee81bcb1585e),
    bytesOfVector (ByteOrder.toBE 32 0x0007593bd4df2cea513db61df64c97ea4ab6a83b45fa633de421828969873299),
    bytesOfVector (ByteOrder.toBE 32 0x3f1dc41ecc062f30e1928e0bfee09197fd8822f6452babbbe23ece7d6662fa5a),
    bytesOfVector (ByteOrder.toBE 32 0x23911a28e45cca1dd32c956023379db3ff21bc3c960bcf57440d3fe0fe5ce4b8),
    bytesOfVector (ByteOrder.toBE 32 0x4009bd6a3003621d390a390a300a310a320a330a340a350a360a370a380a390a),
    bytesOfVector (ByteOrder.toBE 32 0x30be3d3fc2b40b9013c1544902b487723032d643a294eae373d59f405178a23a),
    bytesOfVector (ByteOrder.toBE 32 0x1ff91cd0e4a8a0144c7dc9a99799b3273139469a8101c8c36011d42348675de1),
    bytesOfVector (ByteOrder.toBE 32 0x233082e4103de3b168c115ccbdf6b44426815c86587fb47ee75c418df1cab6fc),
    bytesOfVector (ByteOrder.toBE 32 0xc0088273e916a5f231c0abacf93a37de1c8cf3bbc373582f3dc0ddfc0d6a53ed),
    bytesOfVector (ByteOrder.toBE 32 0x32163047c206ca41f1c41a9ad27f5dca528c8df3cd6f34e2112d6c32b007334e),
    bytesOfVector (ByteOrder.toBE 32 0xe6dc1d7da438c99b616a2c5f35a39009229451c1fedbb3f932bec95b152ad3ce),
    bytesOfVector (ByteOrder.toBE 32 0x38740930ee7ed49f60a26d721ad55445f1a7c9c446055540b45b0e8e15f5d65a),
    bytesOfVector (ByteOrder.toBE 32 0x51e0c608ee442b59c0e7fcfffdd53c4d4fed0a69f8606278bc3d540e1ce1532c),
    bytesOfVector (ByteOrder.toBE 32 0x44a9a0233018df0778474b896bb3ca3dabd2fd5442bc0883123f57a36a2bcc89),
    bytesOfVector (ByteOrder.toBE 32 0xda98e805224befdd33f88789f70c695c861a102ddf7906e712bcd42bac017396),
    bytesOfVector (ByteOrder.toBE 32 0x4626e22a1d30a241be018dbe94b98166e8e660d2302b07000d006e16e20a53b7),
    bytesOfVector (ByteOrder.toBE 32 0x2e9e6205462c432d6ba7258ae294bf8ffa5805fb27d58a1860e86cb91a1586de),
    bytesOfVector (ByteOrder.toBE 32 0x13a40a99d428304b674de60d25337258d2a26a3ca1848052acbe3a6a6a93103d),
    bytesOfVector (ByteOrder.toBE 32 0x881eab4d574a0ae2771d4dc7beb6df508ccb5cdc0e4e72a43aff58446cef9665),
    bytesOfVector (ByteOrder.toBE 32 0xcd1abdd8a9b91e3082c8e21275fc3bf834f7ef333dda94c72949661ff54ee623),
    bytesOfVector (ByteOrder.toBE 32 0x0db3c16299a2d317bcefd810863d9c148a581d3e8adfa2cd4522934f7d42a764),
    bytesOfVector (ByteOrder.toBE 32 0x6f6b2c12ea6b152c300116b062e102239a95afc4adb4937ffb825c6fb97ffd49),
    bytesOfVector (ByteOrder.toBE 32 0x6285252208b7cce323dc38d4c7ee26ea33b048858606f070a95cde20ac251424),
    bytesOfVector (ByteOrder.toBE 9 0xd67e4d6382b1be0012)]).foldl
    ByteArray.fastAppend (ByteArray.emptyWithCapacity 1449)

end Zcash.Primitives.PHGR
